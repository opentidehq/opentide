//! Whether the query itself defines the table that a name of `match()` writes.
//!
//! What is proved: where `table_named` says that the name is a file's, no `defineTable()`
//! among the query's own stages names it (`defined_table`), so the pages read the name as
//! a file's. Where it says that it is a table's, it is the one of the only stage that does.
//! `rows_named` gives the rows of that table as the pages say them (`gives_defined`), read as
//! deep as the table was made, and says whether the stage that reads it is as deep.
//!
//! A table of a saved search that a stage before calls is one of the query's: "it is
//! recommended to define them using the defineTable() function within a saved query. You can
//! then reference this saved query in multiple main queries"
//! (query-joins-methods-adhoc-tables). Two forms no page decides, and the stage that reads the
//! name is left to the vendor: two `defineTable()` of one name, in one text or in two, and a
//! saved search that reads a table of the query which calls it.

use opentide_core::ByteSpan;
use opentide_cql::reading::{Call, Stage as Written, Step};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{each, nodes::is_node};
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::session::refers;
#[cfg(verus_keep_ghost)]
use crate::told::plans::has_all;

#[cfg(verus_keep_ghost)]
use super::flow::tables::{
    depth_tried, gives_as_deep, gives_defined, grants_nothing, is_reference, lemma_defined_placed,
    lemma_read_by_name, lemma_told_still, named_since, said_of_file,
};
#[cfg(verus_keep_ghost)]
use super::kept_tables::{entry_fits, table_plan};
use super::read_written;
use super::saved::Calls;
#[cfg(verus_keep_ghost)]
use super::stages::read::joins::{Defined, defined_by, defined_table, defines, last_defining};
use super::steps::calls::cloned_call;
use super::steps::written::{given, text_written};
use super::{DEPTH, Lowerer};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

verus! {

/// No stage of these has a definition of the table, so there is no last one.
proof fn lemma_none_defines(query: Text, steps: Seq<Step>, name: Text, within: nat)
    requires
        forall|i: int|
            0 <= i < steps.len() ==> defined_by(query, #[trigger] steps[i], name, within) is None,
    ensures
        last_defining(query, steps, name, within) is None,
    decreases steps.len(),
{
    if steps.len() > 0 {
        let before = steps.drop_last();
        assert(defined_by(query, steps[steps.len() - 1], name, within) is None);
        assert forall|i: int| 0 <= i < before.len() implies defined_by(
            query,
            #[trigger] before[i],
            name,
            within,
        ) is None by {
            assert(before[i] == steps[i]);
        }
        lemma_none_defines(query, before, name, within);
    }
}

/// The only stage of these that has one has the last.
proof fn lemma_one_defines(query: Text, steps: Seq<Step>, name: Text, within: nat, at: int)
    requires
        0 <= at < steps.len(),
        defined_by(query, steps[at], name, within) is Some,
        forall|i: int|
            0 <= i < steps.len() && i != at ==> defined_by(
                query,
                #[trigger] steps[i],
                name,
                within,
            ) is None,
    ensures
        last_defining(query, steps, name, within) == defined_by(query, steps[at], name, within),
    decreases steps.len(),
{
    if at != steps.len() - 1 {
        let before = steps.drop_last();
        assert(defined_by(query, steps[steps.len() - 1], name, within) is None);
        assert(before[at] == steps[at]);
        assert forall|i: int| 0 <= i < before.len() && i != at implies defined_by(
            query,
            #[trigger] before[i],
            name,
            within,
        ) is None by {
            assert(before[i] == steps[i]);
        }
        lemma_one_defines(query, before, name, within, at);
    }
}

/// Whether what is said of a name is what the meaning has for it: nothing for a file, and
/// the call at that place for a table.
spec fn said_right(said: Said, is: Option<Defined>) -> bool {
    match said {
        Said::File => is is None,
        Said::Table(found) => is matches Some(one) && one.call == found.call && one.query
            == found.text@ && one.within == found.within as nat,
        Said::Unclear => true,
    }
}

} // verus!

/// The stage that defines a table.
#[verus_verify]
struct Found {
    /// The text it stands in.
    text: String,
    /// Which text that is, as `Lowerer::base` tells them apart.
    base: usize,
    /// The call.
    call: Call,
    /// How many saved searches, each called by the one before, that text is in.
    within: usize,
}

/// Whether two calls are one: the same, at the same place.
// unproved(library): the comparison that `Call` derives
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r ==> *a == *b,
)]
fn same_call(a: &Call, b: &Call) -> bool {
    a == b
}

/// Whether a name ends as a lookup file's does, in `.csv` or `.json`.
// unproved(library): `Path::extension`; it claims nothing
#[verus_verify(external_body)]
fn names_a_file(name: &str) -> bool {
    std::path::Path::new(name)
        .extension()
        .is_some_and(|ending| {
            ending.eq_ignore_ascii_case("csv") || ending.eq_ignore_ascii_case("json")
        })
}

/// What the stages of a text, and of the saved searches that they call, say a name is that
/// `match()` or `readFile()` reads.
#[verus_verify]
enum Said {
    /// None of them defines a table of this name.
    File,
    /// One of them does, which is this one.
    Table(Found),
    /// More than one does, or not all of them are known.
    Unclear,
}

/// What a name is that a stage reads.
#[verus_verify]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Named {
    /// A lookup file.
    File,
    /// The table that the query defines.
    Table,
    /// One or the other, and no page says which.
    Unclear,
}

/// Whether a stage is a `defineTable()` of the table `name` ([`defines`]).
#[verus_spec(r =>
    ensures
        r == defines(*step, name@),
)]
fn names_table(step: &Step, name: &str) -> bool {
    let Written::Call(call) = &step.is else {
        return false;
    };
    if call.name.as_str() != "defineTable" {
        return false;
    }
    let Some(arg) = given(call, "name") else {
        return false;
    };
    let Some(text) = text_written(arg) else {
        return false;
    };
    text.as_str() == name
}

#[verus_verify]
impl Lowerer<'_> {
    /// What the query's own stages say this name is.
    #[verus_spec(r =>
        ensures
            said_right(r, defined_table(self.query@, name@)),
    )]
    fn said_of(&self, name: &str) -> Said {
        let Some(pipeline) = read_written(self.query) else {
            return Said::Unclear;
        };
        self.said_in(
            (self.query, self.calls, self.base),
            &pipeline.steps,
            name,
            0,
        )
    }

    /// The same of some stages of a text, with its calls and what tells its places from
    /// another's.
    #[verus_spec(r =>
        requires
            within <= DEPTH / 2,
        ensures
            said_right(r, last_defining(of.0@, steps@, name@, within as nat)),
        decreases DEPTH / 2 - within, 1int,
    )]
    fn said_in(
        &self,
        of: (&str, &Calls, usize),
        steps: &[Step],
        name: &str,
        within: usize,
    ) -> Said {
        proof_decl! { let ghost query = of.0@; }
        let mut found = Said::File;
        proof_decl! { let ghost mut one: int = 0; }
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                within <= DEPTH / 2,
                query == of.0@,
                next <= steps@.len(),
                !(found is Unclear),
                found is File ==> forall|i: int| 0 <= i < next ==> defined_by(query, #[trigger] steps@[i], name@, within as nat) is None,
                found is Table ==> {
                    &&& 0 <= one < next
                    &&& said_right(found, defined_by(query, steps@[one], name@, within as nat))
                    &&& forall|i: int| 0 <= i < next && i != one ==> defined_by(query, #[trigger] steps@[i], name@, within as nat) is None
                },
            decreases steps@.len() - next,
        ))]
        while next < steps.len() {
            match self.said_by(of, &steps[next], name, within) {
                Said::File => {}
                Said::Table(table) if matches!(found, Said::File) => {
                    found = Said::Table(table);
                    proof! { one = next as int; }
                }
                _ => return Said::Unclear,
            }
            next += 1;
        }
        proof! {
            if found is File {
                lemma_none_defines(query, steps@, name@, within as nat);
            } else {
                lemma_one_defines(query, steps@, name@, within as nat, one);
            }
        }
        found
    }

    /// The same of one stage.
    #[verus_spec(r =>
        requires
            within <= DEPTH / 2,
        ensures
            said_right(r, defined_by(of.0@, *step, name@, within as nat)),
        decreases DEPTH / 2 - within, 0int,
    )]
    fn said_by(&self, of: (&str, &Calls, usize), step: &Step, name: &str, within: usize) -> Said {
        let (query, calls, base) = of;
        if names_table(step, name) {
            return match &step.is {
                Written::Call(call) => Said::Table(Found {
                    text: query.to_owned(),
                    base,
                    call: cloned_call(call),
                    within,
                }),
                _ => Said::Unclear,
            };
        }
        if !matches!(step.is, Written::Saved) {
            return Said::File;
        }
        if within >= DEPTH / 2 {
            return Said::Unclear;
        }
        match self.expansion(query, calls, step.at) {
            Ok(one) => self.said_in((one.text, one.calls, one.base), one.steps, name, within + 1),
            // The context has no search of that name, which is then a box of its own. It may
            // define a table of any name, so only one that is a file's stays a file.
            Err(Why::Unresolved) if names_a_file(name) => Said::File,
            Err(_) => Said::Unclear,
        }
    }

    /// Whether a stage of the query, or of a saved search that it calls, is a `defineTable()`
    /// of this name. It says yes too where not all of them are known.
    #[verus_spec(r =>
        ensures
            !r ==> defined_table(self.query@, name@) is None,
    )]
    pub(super) fn defines_table(&self, name: &str) -> bool {
        !matches!(self.said_of(name), Said::File)
    }

    /// What a name is that a stage reads: a table only where the one stage that defines it, of
    /// this text or of a saved search that it calls, made the table that the lowering has, and
    /// a file only where no stage of any text before this one defined a table of the name.
    #[verus_spec(r =>
        ensures
            r is File ==> defined_table(self.query@, name@) is None,
            r is Table ==> (defined_table(self.query@, name@) matches Some(one)
                && self.tables.made_by(name@, one.call, one.query)),
    )]
    pub(super) fn table_named(&self, name: &str) -> Named {
        match self.said_of(name) {
            Said::File if self.tables.get(name).is_none() => Named::File,
            Said::Table(found) if self.made_of(name, &found) => Named::Table,
            _ => Named::Unclear,
        }
    }

    /// Whether the table of this name that the lowering has is the one that this stage
    /// defines.
    #[verus_spec(r =>
        ensures
            r ==> self.tables.made_by(name@, found.call, found.text@),
    )]
    fn made_of(&self, name: &str, found: &Found) -> bool {
        let Some(table) = self.tables.get(name) else {
            return false;
        };
        table.base == found.base
            && table.text.as_str() == found.text.as_str()
            && same_call(&table.call, &found.call)
    }

    /// A reference to the plan of a table, which gets its name where a stage reads it first.
    /// `None` where another table of the name has been read: one that the query or a saved
    /// search defined before.
    #[verus_spec(r =>
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            r matches Some(rows) ==> refers(rows.formal(), table_plan(name@)),
            r matches Some(rows) ==> forall|one: Defined, depth: nat| #![trigger old(self).tables.made_at(name@, one, depth)]
                old(self).tables.made_at(name@, one, depth) ==> grants_nothing(final(self).plans())
                    || gives_defined(rows.formal(), final(self).plans(), one, depth),
    )]
    pub(super) fn named_table(&mut self, name: &str) -> Option<Plan> {
        proof_decl! { let ghost was = *self; let ghost table = old(self).tables.of(name@)->0; }
        let read = self.tables.get(name)?.plan.is_none();
        let mut named = "table::".to_owned();
        named.push_str(name);
        proof! { assert(named@ =~= table_plan(name@)); }
        if !read {
            if self.s.has_plan(named.as_str()) {
                return None;
            }
            if let Some(plan) = self.tables.taken(name) {
                proof_decl! { let ghost formal = plan.formal(); }
                self.s.plan(named.as_str(), plan, true);
                proof! {
                    let (of, more) = (was.raw_plans(), self.raw_plans());
                    assert(more.plans =~= of.plans.push((named@, formal)));
                    assert(more.plans[of.plans.len() as int] == (named@, formal));
                    assert(has_all(more, of));
                    self.kept@ = was.sure();
                    if was.sure() {
                        assert(was.tables.fit(of));
                        assert(self.tables.fit(more));
                        assert(entry_fits(was.tables.entries()[choose|i: int| was.tables.first_at(i, name@)], of));
                        assert(named_since(table.told@, named@, more));
                        lemma_told_still(table.told@, of, more);
                    }
                }
            }
        }
        let rows = Plan::named(named.as_str());
        proof! {
            if was.sure() {
                let of = was.raw_plans();
                assert(was.tables.fit(of));
                assert(entry_fits(was.tables.entries()[choose|i: int| was.tables.first_at(i, name@)], of));
                assert forall|one: Defined, depth: nat| #![trigger was.tables.made_at(name@, one, depth)]
                    was.tables.made_at(name@, one, depth) implies gives_defined(rows.formal(), self.plans(), one, depth) by {
                    lemma_read_by_name(table.told@, one, named@, self.plans(), rows.formal());
                }
            }
        }
        Some(rows)
    }

    /// The rows that a name of a file or a table stands for, and whether those of a table were
    /// made as deep as this stage is. They are the rows that the pages say its
    /// `defineTable()` gives. `None` where no page says which table the name is, or where the
    /// table has not one of these columns.
    #[verus_spec(r =>
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            r matches Some((rows, deep)) ==> match defined_table(old(self).query@, name@) {
                None => is_reference(rows.formal(), name@, columns@),
                Some(one) => gives_as_deep(rows.formal(), final(self).plans(), one, old(self).depth as nat, deep),
            },
    )]
    pub(super) fn rows_named(
        &mut self,
        name: &str,
        columns: Vec<String>,
        at: ByteSpan,
    ) -> Option<(Plan, bool)> {
        match self.said_of(name) {
            Said::File if self.tables.get(name).is_none() => {
                let bare = Plan::reference(name, columns);
                proof_decl! { let ghost plain = bare.formal(); }
                let rows = placed::plan(&self.s, bare, at);
                proof! {
                    assert(said_of_file(name@, columns@) =~= seq![("name"@, formal::Json::Str(name@)), ("columns"@, each(columns@))]);
                    assert(is_node(plain, "reference"@, said_of_file(name@, columns@)));
                    assert(is_reference(rows.formal(), name@, columns@));
                }
                Some((rows, true))
            }
            Said::Table(found) if self.made_of(name, &found) => {
                let table = self.tables.get(name)?;
                let held = table.columns.as_ref()?;
                if !all_held(&columns, held) {
                    return None;
                }
                let made = table.depth;
                let deep = made >= found.within && made - found.within == self.depth;
                proof_decl! {
                    let ghost one = defined_table(self.query@, name@)->0;
                    let ghost was = *self;
                }
                proof! { assert(was.tables.made_at(name@, one, made as nat)); }
                let bare = self.named_table(name)?;
                proof_decl! { let ghost plain = bare.formal(); }
                let rows = placed::plan(&self.s, bare, at);
                proof! {
                    if !grants_nothing(self.plans()) {
                        lemma_defined_placed(plain, rows.formal(), self.plans(), one, made as nat);
                    }
                    assert(grants_nothing(self.plans()) || gives_defined(rows.formal(), self.plans(), one, made as nat));
                    assert(depth_tried(made as nat));
                    assert(deep ==> made as nat == old(self).depth as nat + one.within);
                }
                Some((rows, deep))
            }
            _ => None,
        }
    }
}

/// Whether each of these columns is one that a table has.
#[verus_spec]
fn all_held(columns: &[String], held: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        let mut found = false;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < columns@.len(),
            decreases held@.len() - k,
        ))]
        while k < held.len() {
            found = found || held[k].as_str() == columns[i].as_str();
            k += 1;
        }
        if !found {
            return false;
        }
        i += 1;
    }
    true
}

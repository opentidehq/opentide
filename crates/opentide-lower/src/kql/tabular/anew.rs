//! `mv-apply` of a pipeline that makes its rows anew: one that counts, groups or projects.
//!
//! No row of the pipeline is one of the table's, so the elements can't be counted beside the
//! row that they are of. The pipeline is a plan of its own, run for each row: it is given what
//! the row has under each column that it reads, and begins with the one row of those.
//!
//! Verus: pending #5243
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
use vstd::prelude::*;

use super::super::Kql;
#[cfg(verus_keep_ghost)]
use super::super::anew::base::passes_cells;
#[cfg(verus_keep_ghost)]
use super::super::anew::covered::{covers_apart, expansion, kinds_anew, passed_of, walks_anew};
#[cfg(verus_keep_ghost)]
use super::super::anew::listed::{title, titles};
#[cfg(verus_keep_ghost)]
use super::super::anew::read::{holds_each, sends_each};
#[cfg(verus_keep_ghost)]
use super::super::anew::walked::{
    is_around, is_first, is_left, is_one, lemma_anew_marked, lemma_anew_none,
    lemma_anew_not_expanded,
    lemma_anew_walked, walked_around,
};
#[cfg(verus_keep_ghost)]
use super::super::anew::{hides, param_of};
#[cfg(verus_keep_ghost)]
use super::super::computed::{are_computed, hides_as};
#[cfg(verus_keep_ghost)]
use super::super::frame::known;
#[cfg(verus_keep_ghost)]
use super::super::meaning::tables::rows::has_column;
#[cfg(verus_keep_ghost)]
use super::super::meaning::tables::shapes::set_columns;
#[cfg(verus_keep_ghost)]
use super::super::spread::are_plain_lists;
#[cfg(verus_keep_ghost)]
use super::super::staged::walks_stage;
use super::super::tree::{Does, Expand, Gives, Item, Name, Says, Stage};
use super::super::types::{Columns, Table, Type};
use super::computed;
use super::lists;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::pattern::views;
use crate::session::is_among;

/// The parameter that the value of a column is passed in as.
// unproved(library): two texts as one
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == param_of(name@),
)]
fn param_name(name: &str) -> String {
    format!("row::{name}")
}

/// The column that holds it beside the row's own.
// unproved(library): two texts as one
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == hides(name@),
)]
fn held_name(name: &str) -> String {
    format!("param::row::{name}")
}

/// Whether one of these is the name.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == super::super::anew::covered::is_asked(names@, name@),
)]
fn is_asked(names: &[Name], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k]).text@ != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].text.as_str() == name {
            proof! { assert(names@[i as int].text@ == name@); }
            return true;
        }
        i += 1;
    }
    false
}

/// The columns of a table that an `mv-apply` writes the names of.
#[verus_verify]
#[verus_spec(r =>
    ensures
        known(r@) == passed_of(known(of@), names@),
)]
fn passed_columns(of: &[(String, Type)], names: &[Name]) -> Columns {
    let mut made: Columns = Vec::new();
    let mut i = 0;
    proof! {
        reveal(Seq::filter);
        assert(known(of@).take(0) =~= Seq::empty());
        assert(known(made@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            known(made@) == passed_of(known(of@).take(i as int), names@),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let (name, ty) = &of[i];
        proof_decl! { let ghost before = made@; }
        proof! {
            reveal(Seq::filter);
            let more = known(of@).take(i + 1);
            assert(more.drop_last() =~= known(of@).take(i as int));
            assert(more.last() == known(of@)[i as int]);
        }
        if is_asked(names, name) {
            made.push((name.clone(), *ty));
            proof! { assert(known(made@) =~= known(before).push((name@, *ty))); }
        }
        i += 1;
    }
    proof! { assert(known(of@).take(i as int) =~= known(of@)); }
    made
}

/// What passes some columns of a row on to a plan of its own.
#[verus_verify]
struct Passed {
    /// The columns' names.
    names: Vec<String>,
    /// The one row that the plan begins with: a parameter for each column.
    cells: Vec<Term>,
    /// The columns that hold what the parameters are, set beside the row's own.
    set: Vec<(String, Term)>,
    /// The parameters.
    params: Vec<(String, Term)>,
    /// The names of those columns, which go again.
    after: Vec<String>,
}

/// Each column of the row goes as it stands: a list of one is no element here.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r.names@.len() == cols@.len(),
        forall|c: int| 0 <= c < r.names@.len() ==> (#[trigger] r.names@[c])@ == cols@[c].0@,
        passes_cells(r.cells@, cols@),
        holds_each(r.set@, cols@),
        sends_each(r.params@, cols@),
        r.after@.len() == cols@.len(),
        forall|c: int| 0 <= c < r.after@.len() ==> (#[trigger] r.after@[c])@ == hides(cols@[c].0@),
)]
fn passed(cols: &[(String, Type)]) -> Passed {
    let mut names: Vec<String> = Vec::new();
    let mut cells: Vec<Term> = Vec::new();
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut params: Vec<(String, Term)> = Vec::new();
    let mut after: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= cols@.len(),
            names@.len() == i,
            forall|c: int| 0 <= c < i ==> (#[trigger] names@[c])@ == cols@[c].0@,
            passes_cells(cells@, cols@.take(i as int)),
            holds_each(set@, cols@.take(i as int)),
            sends_each(params@, cols@.take(i as int)),
            after@.len() == i,
            forall|c: int| 0 <= c < i ==> (#[trigger] after@[c])@ == hides(cols@[c].0@),
        decreases cols@.len() - i,
    ))]
    while i < cols.len() {
        let name = cols[i].0.as_str();
        proof_decl! { let ghost (cells0, set0, params0) = (cells@, set@, params@); }
        names.push(name.to_owned());
        cells.push(Term::param(&param_name(name)));
        set.push((held_name(name), Term::held(name, None)));
        params.push((param_name(name), Term::held(&held_name(name), None)));
        after.push(held_name(name));
        proof! {
            let (was, is) = (cols@.take(i as int), cols@.take(i + 1));
            assert(is =~= was.push(cols@[i as int]));
            assert(forall|c: int| 0 <= c < i ==> #[trigger] cells@[c] == cells0[c]);
            assert(forall|c: int| 0 <= c < i ==> #[trigger] set@[c] == set0[c]);
            assert(forall|c: int| 0 <= c < i ==> #[trigger] params@[c] == params0[c]);
        }
        i += 1;
    }
    proof! { assert(cols@.take(i as int) =~= cols@); }
    Passed {
        names,
        cells,
        set,
        params,
        after,
    }
}

/// The name that a list has of its own; none where its column names it.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r@ == title(*of),
)]
fn title_of(of: &Item) -> String {
    match &of.gives {
        Gives::Named(name, _) => name.clone(),
        Gives::Unnamed(e) => match &e.says {
            Says::Name(name) => name.text.clone(),
            _ => String::new(),
        },
        _ => String::new(),
    }
}

/// The names of the lists.
#[verus_verify]
#[verus_spec(r =>
    ensures
        views(r@) == titles(*of),
)]
fn titles_of(of: &Expand) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.lists@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k])@ == title(of.lists@[k].0),
        decreases of.lists@.len() - i,
    ))]
    while i < of.lists.len() {
        all.push(title_of(&of.lists[i].0));
        i += 1;
    }
    proof! { assert(views(all@) =~= titles(*of)); }
    all
}

/// Whether the stages are ones that are shown here, and one makes its rows anew.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == kinds_anew(stages@),
)]
fn are_anew(stages: &[Stage]) -> bool {
    let mut anew = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= stages@.len(),
            forall|k: int| 0 <= k < i ==> super::super::anew::covered::is_kind(#[trigger] stages@[k]),
            anew == super::super::anew::full::is_anew(stages@, i as nat),
        decreases stages@.len() - i,
    ))]
    while i < stages.len() {
        let makes = match &stages[i].is {
            Does::Count(_) | Does::Project(_) | Does::Summarize(..) => true,
            Does::Where(Some(_)) | Does::Take(..) | Does::Top(..) | Does::Extend(_) => false,
            _ => {
                proof! { assert(!super::super::anew::covered::is_kind(stages@[i as int])); }
                return false;
            }
        };
        proof! {
            let (was, is) = (
                super::super::anew::full::is_anew(stages@, i as nat),
                super::super::anew::full::is_anew(stages@, (i + 1) as nat),
            );
            assert(makes == super::super::anew::full::makes_anew(stages@[i as int]));
            if was {
                let k = choose|k: int| 0 <= k < i && k < stages@.len()
                    && super::super::anew::full::makes_anew(#[trigger] stages@[k]);
                assert(super::super::anew::full::makes_anew(stages@[k]));
            }
            assert(is == (was || makes));
        }
        anew = anew || makes;
        i += 1;
    }
    anew
}

/// Whether a column is among these.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == has_column(known(columns@), name@),
)]
fn has(columns: &[(String, Type)], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] known(columns@)[k]).0 != name@,
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if columns[i].0.as_str() == name {
            proof! { assert(known(columns@)[i as int].0 == name@); }
            return true;
        }
        i += 1;
    }
    false
}

/// The names that the row gives up before the pipeline's columns are put beside it: an `apply`
/// gives the row's value where the plan's is missing, and here null is the value.
#[verus_verify]
#[verus_spec(r =>
    ensures
        forall|name: Seq<char>| #[trigger] views(r@).contains(name) <==> views(listed@).contains(name)
            || has_column(known(made@), name),
)]
fn given_up(listed: Vec<String>, made: &[(String, Type)]) -> Vec<String> {
    proof_decl! { let ghost first = listed@; }
    let mut gone = listed;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= made@.len(),
            forall|name: Seq<char>| #[trigger] views(gone@).contains(name) <==> views(first).contains(name)
                || exists|k: int| 0 <= k < i && (#[trigger] known(made@)[k]).0 == name,
        decreases made@.len() - i,
    ))]
    while i < made.len() {
        proof_decl! { let ghost before = gone@; }
        let name = made[i].0.as_str();
        if !is_among(&gone, name) {
            gone.push(name.to_owned());
        }
        proof! {
            assert(known(made@)[i as int].0 == made@[i as int].0@);
            if gone@ != before {
                assert(views(gone@) =~= views(before).push(made@[i as int].0@));
                assert forall|name: Seq<char>| #[trigger] views(gone@).contains(name) <==> views(before).contains(name)
                    || name == made@[i as int].0@ by {
                    if views(before).contains(name) {
                        let k = choose|k: int| 0 <= k < views(before).len() && views(before)[k] == name;
                        assert(views(gone@)[k] == name);
                    }
                    if name == made@[i as int].0@ {
                        assert(views(gone@)[before.len() as int] == name);
                    }
                }
            }
        }
        i += 1;
    }
    gone
}

/// The columns of a table that an `mv-apply` leaves: those that are no list of it, or that its
/// pipeline gives again.
#[verus_verify]
#[verus_spec(r =>
    ensures
        known(r@) == known(of@).filter(
            |c: (Seq<char>, Type)| !views(listed@).contains(c.0) || has_column(known(made@), c.0),
        ),
)]
fn left_of(of: &[(String, Type)], listed: &[String], made: &[(String, Type)]) -> Columns {
    let mut left: Columns = Vec::new();
    let mut i = 0;
    proof_decl! {
        let ghost stays = |c: (Seq<char>, Type)| !views(listed@).contains(c.0) || has_column(known(made@), c.0);
    }
    proof! {
        reveal(Seq::filter);
        assert(known(of@).take(0) =~= Seq::empty());
        assert(known(left@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            stays == (|c: (Seq<char>, Type)| !views(listed@).contains(c.0) || has_column(known(made@), c.0)),
            known(left@) == known(of@).take(i as int).filter(stays),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let (name, ty) = &of[i];
        proof_decl! { let ghost before = left@; }
        proof! {
            reveal(Seq::filter);
            let more = known(of@).take(i + 1);
            assert(more.drop_last() =~= known(of@).take(i as int));
            assert(more.last() == known(of@)[i as int]);
        }
        if !is_among(listed, name) || has(made, name) {
            left.push((name.clone(), *ty));
            proof! { assert(known(left@) =~= known(before).push((name@, *ty))); }
        }
        i += 1;
    }
    proof! { assert(known(of@).take(i as int) =~= known(of@)); }
    left
}

/// Whether a column has its lists still.
// unproved(pending #5243): the proof takes either answer, so nothing is said of it
#[verus_verify(external_body)]
fn has_its_lists(table: &Table, name: &str) -> bool {
    table.copies.has_list(name)
}

/// The same of a column that is no copy.
// unproved(pending #5243): the proof takes either answer, so nothing is said of it
#[verus_verify(external_body)]
fn has_lists_of_its_own(table: &Table, name: &str) -> bool {
    table.copies.source(name) == name && table.copies.has_list(name)
}

/// The table of one row, with the lists that the row's columns still have.
#[verus_verify]
#[verus_spec(r =>
    requires
        table.copies.keeps_none(),
    ensures
        r == (Table { copies: r.copies, ..table }),
        r.copies.keeps_none(),
)]
fn with_lists(mut table: Table, of: &Table) -> Table {
    let mut i = 0;
    proof_decl! { let ghost was = table; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            table == (Table { copies: table.copies, ..was }),
            table.copies.keeps_none(),
        decreases table.columns@.len() - i,
    ))]
    while i < table.columns.len() {
        let has_list = has_its_lists(of, &table.columns[i].0);
        table.copies.says(&table.columns[i].0, has_list);
        i += 1;
    }
    table
}

/// A table beside what the pipeline made: each column that it gives is new, with the lists that
/// the pipeline left it.
#[verus_verify]
#[verus_spec(r =>
    requires
        table.copies.keeps_none(),
    ensures
        r == (Table { columns: r.columns, copies: r.copies, ..table }),
        known(r.columns@) == set_columns(known(table.columns@), known(made.columns@), made.columns@.len()),
        r.copies.keeps_none(),
)]
fn with_made(mut table: Table, made: &Table) -> Table {
    let mut i = 0;
    proof_decl! { let ghost was = table; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= made.columns@.len(),
            table == (Table { columns: table.columns, copies: table.copies, ..was }),
            known(table.columns@) == set_columns(known(was.columns@), known(made.columns@), i as nat),
            table.copies.keeps_none(),
        decreases made.columns@.len() - i,
    ))]
    while i < made.columns.len() {
        let (name, ty) = &made.columns[i];
        table.set(name, *ty);
        let has_list = has_lists_of_its_own(made, name);
        table.copies.says(name, has_list);
        proof! { assert(known(made.columns@)[i as int] == (name@, *ty)); }
        i += 1;
    }
    table
}

/// What goes around the plan of a pipeline: the columns that are passed on, each set in a hidden
/// column first, the parameters that they are, and the hidden columns, which go after it.
#[verus_verify]
struct Around {
    /// The hidden columns.
    set: Vec<(String, Term)>,
    /// The parameters.
    params: Vec<(String, Term)>,
    /// The names of the hidden columns.
    after: Vec<String>,
}

/// The table with what the pipeline makes of each row beside it.
#[verus_verify]
#[verus_spec(r =>
    with
        Ghost(cols): Ghost<Seq<(String, Type)>>,
    requires
        !table.open,
        table.order@.len() == 0,
        table.copies.keeps_none(),
        holds_each(around.set@, cols),
        sends_each(around.params@, cols),
        around.after@.len() == cols.len(),
        forall|c: int| 0 <= c < around.after@.len() ==> (#[trigger] around.after@[c])@ == hides(cols[c].0@),
    ensures
        exists|gone: Seq<String>, second: formal::Json, third: formal::Json| is_left(table, made, r, *of, gone)
            && #[trigger] is_around(
                table.plan.formal(), second, third, r.plan.formal(), made.plan.formal(), cols,
                around.set@, around.params@, gone, around.after@,
            ),
)]
fn put_around(table: Table, of: &Expand, made: Table, around: Around) -> Table {
    proof_decl! { let ghost (from, made0, around0) = (table, made, around); }
    let listed = titles_of(of);
    let Table {
        plan,
        columns,
        open,
        order,
        copies,
        ..
    } = table;
    let Around { set, params, after } = around;
    let columns = left_of(&columns, &listed, &made.columns);
    let gone = given_up(listed, &made.columns);
    proof_decl! { let ghost gone0 = gone@; }
    let given = plan.replace(set, gone);
    proof_decl! { let ghost second = given.formal(); }
    let table = Table {
        plan: given,
        columns,
        open,
        order,
        split: Vec::new(),
        copies,
    };
    let table = with_made(table, &made);
    let run = table.plan.apply(params, made.plan, false);
    proof_decl! { let ghost third = run.formal(); }
    let plan = run.without(after);
    let r = Table { plan, ..table };
    proof! {
        assert(is_left(from, made0, r, *of, gone0));
        assert(is_around(
            from.plan.formal(), second, third, r.plan.formal(), made0.plan.formal(), cols,
            around0.set@, around0.params@, gone0, around0.after@,
        ));
    }
    r
}

#[verus_verify]
impl Kql<'_> {
    /// The one row for each element of the lists; none where they are neither columns nor
    /// computed.
    #[verus_spec(r =>
        requires
            of.limit is None,
            of.index is None,
        ensures
            r is None ==> *final(self) == *old(self) && !are_plain_lists(known(one.columns@), *of) && !(
                are_computed(known(one.columns@), *of) && forall|i: int|
                    0 <= i < of.lists@.len() ==> !has_column(known(one.columns@), #[trigger] hides_as(*of, i))
            ),
            r matches Some(mid) ==> forall|s: Stage| (s.is matches Does::Expand(x) && x == *of)
                ==> #[trigger] walks_stage(*old(self), one, *final(self), mid, s),
        decreases *of, 1nat,
    )]
    fn each_listed(&mut self, one: Table, of: &Expand) -> Option<Table> {
        if let Some(pairs) = lists::lists_by_name(&one, of) {
            Some(self.applied_in_place(one, of, pairs))
        } else if computed::are_computed_apart(&one, of) {
            Some(self.computed(one, of))
        } else {
            None
        }
    }

    /// Such an `mv-apply`. The table is given back where it is none that is shown.
    #[cfg_attr(
        target_pointer_width = "64",
        expect(
            clippy::result_large_err,
            reason = "the table is moved in, and moved back where it is none"
        )
    )]
    #[expect(clippy::ptr_arg, reason = "a proof that the walk ends reads the `Vec`")]
    #[verus_spec(r =>
        with
            Ghost(whole): Ghost<Stage>,
        requires
            whole.is matches Does::Apply(x, then, _) && x == *of && then == *stages,
            ordered == old(self).ordered,
        ensures
            r matches Err(left) ==> left == table && *final(self) == *old(self),
            walks_anew(ordered, *old(self), table, *final(self), r, whole),
        decreases whole, 5nat,
    )]
    pub(super) fn applied_anew(
        &mut self,
        table: Table,
        of: &Expand,
        stages: &Vec<Stage>,
        at: ByteSpan,
        ordered: bool,
    ) -> Result<Table, Table> {
        proof_decl! { let ghost (k, from, s) = (*self, table, whole); }
        let Some(asked) = &of.asked else {
            proof! { lemma_anew_none(ordered, k, from, s); }
            return Err(table);
        };
        if table.open
            || !table.order.is_empty()
            || !table.copies.is_clear()
            || !are_anew(stages)
            || of.index.is_some()
            || of.limit.is_some()
        {
            proof! { lemma_anew_none(ordered, k, from, s); }
            return Err(table);
        }
        let cols = passed_columns(&table.columns, asked);
        proof_decl! { let ghost names = cols@; }
        let Passed {
            names: written,
            cells,
            set,
            params,
            after,
        } = passed(&cols);
        proof_decl! { let ghost (written0, cells0, set0, params0, after0) = (written@, cells, set@, params@, after@); }
        let rows = vec![cells];
        proof! { assert(rows@ =~= seq![cells0]); }
        let one = Table::new(Plan::values(written, rows), cols, false);
        let one = with_lists(one, &table);
        proof_decl! { let ghost first = one; }
        let plans = self.s.plans();
        let Some(mid) = self.each_listed(one, of) else {
            proof! { lemma_anew_not_expanded(ordered, k, from, first, s, names); }
            return Err(table);
        };
        proof_decl! { let ghost (k1, mid0) = (*self, mid); }
        proof! { assert(walks_stage(k, first, k1, mid0, expansion(s))); }
        let made = self.stages(stages, mid, ordered);
        proof_decl! { let ghost (k2, made0) = (*self, made); }
        if self.s.plans() != plans {
            // Nothing that `asked` lets through names a plan. One would be read outside of the
            // row, so the query is one box then.
            self.s.too_large(at);
            proof! { lemma_anew_marked(ordered, k, from, first, k1, mid0, *self, made, s, names); }
            return Ok(made);
        }
        proof_decl! { let ghost of0 = *of; }
        proof_with! { Ghost(names) }
        let r = put_around(table, of, made, Around { set, params, after });
        proof_decl! {
            let ghost (gone0, second, third) = choose|gone: Seq<String>, second: formal::Json, third: formal::Json|
                is_left(from, made0, r, of0, gone) && #[trigger] is_around(
                    from.plan.formal(), second, third, r.plan.formal(), made0.plan.formal(), names,
                    set0, params0, gone, after0,
                );
        }
        proof! {
            assert(is_first(first, names));
            assert(is_one(first.plan.formal(), names, written0, cells0));
            assert(known(names) == passed_of(known(from.columns@), asked@));
            assert(is_left(from, made0, r, of0, gone0));
            assert(expansion(s).is matches Does::Expand(x) && x == of0);
            assert(walks_stage(k, first, k1, mid0, expansion(s)));
            assert(k2.s.named().len() == k.s.named().len());
            assert(walked_around(
                ordered, k, from, first, k1, mid0, k2, made0, r, s, names, written0, cells0,
                set0, params0, gone0, after0, second, third,
            ));
            lemma_anew_walked(
                ordered, k, from, first, k1, mid0, k2, made0, r, s, names, written0, cells0,
                set0, params0, gone0, after0, second, third,
            );
        }
        Ok(r)
    }
}

//! `mv-expand` and `mv-apply`.
//!
//! Verus: pending #5243

use super::applied::{applied_column, reads_around};
use super::columns::{list_of, reads_all};
use super::computed::as_hidden;
use super::lists::{element_as, list_names, number_name};
use super::{Item, field_of, held};
use crate::esql::value::stored;
use crate::form::{Constant, Plan, Predicate, Term};
use crate::kql::applied_term::listed_column;
use crate::kql::convert::{elements_of, is_exact, whole_list, whole_of};
use crate::kql::copies::Copies;
use crate::kql::scalar::Row;
#[cfg(verus_keep_ghost)]
use crate::kql::spread::list_of as written_list;
use crate::kql::tree::{Does, Expand, Expr, Gives, Name, Says, Stage, Stands};
use crate::kql::types::{Columns, Table, Type};
use crate::kql::{Kql, tree};
use crate::words::{BoxRows, DropKeep, Maps};
use opentide_core::ByteSpan;
use vstd::prelude::*;

/// The column's name, where the stage has one list, which is a column by its name, with no type.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(name) ==> of.lists@.len() == 1 && of.lists@[0].0.gives is Unnamed
            && of.lists@[0].1 is None && written_list(of.lists@[0].0) == Some(name@),
)]
fn plain_list(of: &Expand) -> Option<&str> {
    if of.lists.len() != 1 || of.lists[0].1.is_some() {
        return None;
    }
    match &of.lists[0].0.gives {
        Gives::Unnamed(Expr {
            says: Says::Name(one),
            ..
        }) if matches!(one.stands, Stands::Nothing) => Some(one.text.as_str()),
        _ => None,
    }
}

/// Whether the elements of a list are asked as a type, which a list of one is not of: to tell
/// one, their list is kept beside them.
// unproved(no-decision): it asks one thing
fn is_asked(to: Option<Type>) -> bool {
    to.is_some_and(|to| !to.is_loose())
}

/// What a hidden column is set to for a stage of this name to expand.
fn list_term(stage: &str, term: Term) -> Term {
    if stage == "mv-expand" || is_exact(term.draft()) {
        term
    } else if let Some(name) = field_of(&term).map(str::to_owned) {
        listed_column(term, &name)
    } else {
        whole_list(elements_of(term))
    }
}

/// The name of a hidden list of `mv-apply`: no column of the query's is written over by it, or
/// dropped with it.
fn free_hidden(table: &Table, set: &[(String, Term)], name: &str) -> String {
    let mut hidden = as_hidden(name);
    while table.find(&hidden).is_some() || set.iter().any(|(had, _)| *had == hidden) {
        hidden = as_hidden(&hidden);
    }
    hidden
}

/// The one column of a stage that [`applied_column`] expands: of a closed table, under its
/// own name and as itself, with no number, no limit and no copy that has its list.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
fn lone_column<'a>(
    of: &'a Expand,
    table: &Table,
    copies: &Copies,
    made: &str,
    term: &Term,
) -> Option<&'a str> {
    if of.index.is_some() || of.limit.is_some() || of.as_arrays || table.open {
        return None;
    }
    plain_list(of).filter(|&name| {
        table.find(name).is_some()
            && !of.later.iter().any(|later| later == made)
            // Its list is set in a column of this name, which the table must not have.
            && table.find(&as_hidden(name)).is_none()
            && !copies.has_list(name)
            && stored(name) == name
            && made == name
            && field_of(term) == Some(name)
    })
}

/// What an expansion sets is no copy of anything, and an element whose own list
/// is kept has that list.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn said(copies: &mut Copies, names: &[String], kept: &[(String, String)]) {
    for name in names {
        copies.forget(name);
    }
    for (_, name) in kept {
        copies.says(name, true);
    }
}

/// The rows that the pipeline of `mv-apply` is given: each element of the lists,
/// with its number in `index`, and each list that is `kept` set beside them first.
// unproved(pending #5243): what `mv-apply` reads, and no stage that is covered
#[verus_verify(external_body)]
fn each_kept(
    plan: Plan,
    expand: Vec<(String, String)>,
    index: Option<&str>,
    kept: &[(String, String)],
    then: Vec<(String, Term)>,
) -> Plan {
    let place = index.or((!kept.is_empty()).then_some("index::1"));
    let plan = if kept.is_empty() {
        plan
    } else {
        let lists = kept
            .iter()
            .map(|(list, name)| (list.clone(), Term::held(name, None)));
        plan.map(lists.collect())
    };
    let plan = plan.expand(expand, DropKeep::Keep, DropKeep::Drop, Maps::Entries);
    let plan = match place {
        Some(place) => numbered(plan, place, None, kept),
        None => plan,
    };
    let mut gone: Vec<String> = kept.iter().map(|(list, _)| list.clone()).collect();
    if index.is_none() {
        gone.extend(place.map(str::to_owned));
    }
    finished(plan, then, &gone)
}

/// The list of a column or of a value, as it stands where it can be read so.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn own_list(stage: &str, column: Option<String>, term: Term, copies: &Copies) -> Term {
    let list = match column {
        Some(column) => Term::field(copies.source(&column), None),
        None => list_term(stage, held::with_lists(term, copies).0),
    };
    held::read(&list)
}

/// The rows of an expansion with the elements read as their types, and without
/// the columns that only held the lists.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn finished(plan: Plan, then: Vec<(String, Term)>, gone: &[String]) -> Plan {
    match (then.is_empty(), gone.is_empty()) {
        (true, true) => plan,
        (true, false) => plan.without(gone.to_vec()),
        (false, true) => plan.map(then),
        (false, false) => plan.map(then).with("drop", list_of(gone)),
    }
}

/// The rows of an expansion with the number of each element in `place`: with no
/// more of them than `most`, and each element whose own list is `kept` as it
/// stands in that list.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn numbered(plan: Plan, place: &str, most: Option<i64>, kept: &[(String, String)]) -> Plan {
    let plan = plan.with("index", place);
    let plan = match most {
        Some(most) => plan.filter(Predicate::test(
            Term::field(place, None),
            crate::form::Op::Lt,
            vec![Term::constant(Constant::Int(most))],
            // What no list gave an element is one row, with the number 0.
            crate::words::Truth::True,
        )),
        None => plan,
    };
    if kept.is_empty() {
        return plan;
    }
    let made = kept
        .iter()
        .map(|(list, name)| held::element(name, list, place));
    plan.map(made.collect())
}

/// Whether a stage is a `summarize` of all its rows with an aggregate of every column, as
/// `arg_max(x, *)`, or a `mv-apply` with one in it.
// unproved(pending #5243)
fn takes_every_column(stage: &Stage) -> bool {
    let (aggregates, keys) = match &stage.is {
        Does::Summarize(aggregates, keys) => (aggregates, keys),
        Does::Apply(_, inner, _) => return inner.iter().any(takes_every_column),
        _ => return false,
    };
    let is_star = |item: &tree::Item| {
        (item.call()).is_some_and(|(call, _)| call.args.iter().any(tree::Argument::is_star))
    };
    keys.is_empty() && aggregates.iter().any(is_star)
}

impl Kql<'_> {
    /// `mv-expand`.
    pub(super) fn expanded_rows(&mut self, table: Table, of: &Expand, at: ByteSpan) -> Table {
        if of.as_arrays {
            return self.unlowered("mv-expand", at, table, BoxRows::Any);
        }
        self.elements(table, of, "mv-expand", at).0
    }

    /// The columns of a table, and those of `names` that it has too: where not all of its columns
    /// are known, what the query reads of the same rows before the stage gives the name, or in one
    /// of its lists, shows that the table has the column ([`crate::kql::shown`]). A name with a
    /// number after it shows nothing: the query may mean the column that this stage gives.
    // unproved(pending #5243)
    fn with_told<'n>(
        &self,
        table: &Table,
        of: &Expand,
        names: impl IntoIterator<Item = &'n String>,
    ) -> Columns {
        let mut columns = table.columns.clone();
        for name in names {
            let is_told = self.told.contains(name) && of.shown.contains(name);
            if table.open && is_told && table.find(name).is_none() {
                columns.push((name.clone(), Type::Dyn));
            }
        }
        columns
    }

    /// What each list of `mv-expand` or `mv-apply` reads of a row, under the name that it
    /// has after the stage ([`list_names`]), and the type that it asks for.
    // unproved(pending #5243)
    fn read_lists(
        &mut self,
        table: &Table,
        copies: &Copies,
        of: &Expand,
        rewrites: bool,
    ) -> Vec<(Option<Item>, Option<Type>)> {
        let mut own = Vec::new();
        let mut read = Vec::new();
        for (item, to) in &of.lists {
            own.push(match &item.gives {
                Gives::Named(name, _) => Some(name.clone()),
                Gives::Unnamed(of) => self.title(of, &Row::of(table)),
                Gives::Several(..) => None,
            });
            let mut row = Row::of(table);
            row.copies = Some(copies);
            read.push((self.items([item], &mut row).pop(), *to));
        }
        let columns = self.with_told(table, of, own.iter().flatten());
        let names = list_names(&columns, &own, of.index.as_ref(), rewrites);
        for ((made, _), name) in read.iter_mut().zip(names) {
            if let Some(made) = made {
                made.plain &= made.name == name;
                made.name = name;
            }
        }
        read
    }

    /// A row for each element of some columns, for the stage of this name, and the
    /// names that the elements and their number have; or a box for the stage, and no
    /// names.
    // unproved(pending #5243)
    pub(super) fn elements(
        &mut self,
        table: Table,
        of: &Expand,
        stage: &str,
        at: ByteSpan,
    ) -> (Table, Option<Vec<String>>) {
        let most = match &of.limit {
            None => None,
            Some(of) => match whole_of(&self.term(of, &mut Row::nothing()).0) {
                Some(n) => Some(n),
                None => return (self.unlowered(stage, at, table, BoxRows::Any), None),
            },
        };
        let index = &of.index;
        let mut set = Vec::new();
        let mut gone = Vec::new();
        let mut expand = Vec::new();
        let mut then = Vec::new();
        let mut table = table;
        let mut names: Vec<String> = Vec::new();
        // The elements whose own lists a later stage makes rows of, or that are asked as a type,
        // each with its list.
        let mut kept = Vec::new();
        // Every list is read before any of them is replaced.
        let mut copies = std::mem::take(&mut table.copies);
        // And each is read of the row as it came: the type that one is given is that
        // of its elements, not of the list that another names.
        let read = self.read_lists(&table, &copies, of, stage == "mv-expand");
        // One plain column of lists of a closed table: the expansion that is proved.
        if stage == "mv-apply"
            && let Some((Some(made), _)) = read.first()
            && let Some(name) = lone_column(of, &table, &copies, &made.name, &made.term)
        {
            table.copies = copies;
            if let Some((Some(made), _)) = read.into_iter().next() {
                let table = applied_column(table, of, name, name, made.term);
                return (table, Some(vec![name.to_owned()]));
            }
            return (self.unlowered(stage, at, table, BoxRows::Any), None);
        }
        for (n, (made, to)) in read.into_iter().enumerate() {
            let Some(made) = made else { continue };
            names.push(made.name.clone());
            // A column as the event has it: read as a value, a list of one is
            // its element, and a bag has a row for each of its keys. A copy of one
            // was read as a value, so what it copies is asked.
            // To `mv-apply` an element that was a list of one is one row, whatever it is.
            let column = field_of(&made.term);
            let column = column.filter(|name| stage == "mv-expand" || copies.has_list(name));
            // What is said of a list that a later one writes over goes with it.
            then.retain(|(name, _)| *name != made.name);
            kept.retain(|(_, name)| *name != made.name);
            let from = if is_asked(to) || of.later.contains(&made.name) {
                let hidden = free_hidden(&table, &set, &made.name);
                let column = column.map(str::to_owned);
                let list = own_list(stage, column, made.term, &copies);
                set.push((hidden.clone(), list));
                gone.push(hidden.clone());
                kept.push((hidden.clone(), made.name.clone()));
                hidden
            } else if let Some(column) = column {
                copies.source(column).to_owned()
            } else {
                // `mv-apply` names it after its column, as the computed lists do: each of
                // its lists has a name of its own.
                let hidden = if stage == "mv-apply" {
                    free_hidden(&table, &set, &made.name)
                } else {
                    format!("list::{}", n + 1)
                };
                let term = if stage == "mv-apply" {
                    held::with_lists(made.term, &copies).0
                } else {
                    made.term
                };
                let list = list_term(stage, term);
                set.push((hidden.clone(), list));
                gone.push(hidden.clone());
                hidden
            };
            expand.push((from, made.name.clone()));
            table.set(&made.name, Type::Dyn);
            if let Some(to) = to
                && !to.is_loose()
            {
                let term = element_as(self.s.followed(), &made.name, to);
                then.push((made.name.clone(), term));
                table.set(&made.name, to);
            }
        }
        said(&mut copies, &names, &kept);
        table.copies = copies;
        // The columns have the lists by now, as the number's name asks.
        let taken = self.with_told(&table, of, index.as_ref());
        let number = number_name(&taken, &expand, index.as_ref());
        let place = number
            .clone()
            .or_else(|| (most.is_some() || !kept.is_empty()).then(|| "index::1".to_owned()));
        if let Some(number) = number {
            table.set(&number, Type::Long);
            names.push(number);
        } else if let Some(hidden) = &place {
            gone.push(hidden.clone());
        }
        let table = table.with(|plan| {
            let plan = if set.is_empty() { plan } else { plan.map(set) };
            let plan = plan.expand(expand, DropKeep::Keep, DropKeep::Drop, Maps::Entries);
            let plan = match &place {
                Some(name) => numbered(plan, name, most, &kept),
                None => plan,
            };
            finished(plan, then, &gone)
        });
        (table, Some(names))
    }

    /// Whether what `mv-apply` does with each element depends on that element and
    /// its row alone, and can be done where the element stands beside the row: any
    /// `where` and `extend`, and one `project`.
    // unproved(pending #5243)
    fn is_row_by_row(&self, table: &Table, of: &Expand, stages: &[Stage]) -> bool {
        // These read the elements around one.
        if self.names.iter().any(|name| reads_around(name)) {
            return false;
        }
        // The columns that the pipeline makes. A `project` leaves them out, and
        // then the row's own column of the name is there again.
        let mut own: Vec<Option<&str>> = Vec::new();
        let mut projected = false;
        for stage in stages {
            match &stage.is {
                // `*` finds nothing in the list itself, which stands beside the element.
                Does::Where(Some(of)) if reads_all(of) => return false,
                // That a list is asked for later changes no row.
                Does::Where(_) | Does::Listed(_) => {}
                // A column without a name takes `Column1`, whatever the row has.
                Does::Extend(items) | Does::Project(items)
                    if !items.iter().all(|item| self.is_titled(item, table)) =>
                {
                    return false;
                }
                Does::Extend(items) => own.extend(items.iter().map(|item| match &item.gives {
                    Gives::Named(name, _) => Some(name.as_str()),
                    _ => None,
                })),
                Does::Project(_) if !projected => {
                    projected = true;
                    let is_new = |name: Option<&str>| {
                        name.is_some_and(|name| !table.open && table.find(name).is_none())
                    };
                    // The number's name is one that no column of the table has
                    // ([`number_name`]), but a table may have others.
                    let number_hides = of.index.is_some() && table.open;
                    if number_hides || !own.iter().copied().all(is_new) {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        true
    }

    /// Whether an item's column has a name of its own.
    fn is_titled(&self, item: &tree::Item, table: &Table) -> bool {
        match &item.gives {
            Gives::Named(..) => true,
            Gives::Unnamed(of) => self.title(of, &Row::of(table)).is_some(),
            Gives::Several(..) => false,
        }
    }

    /// `mv-apply` of such a pipeline: a row for each element, as `mv-expand` makes
    /// them, and the stages over those.
    // unproved(pending #5243)
    fn applied_row_by_row(
        &mut self,
        table: Table,
        of: &Expand,
        stages: &[Stage],
        at: ByteSpan,
    ) -> Table {
        // Where nothing but `where` and `extend` works on one plain column, the walk is the
        // proved one.
        let table = match self.applied_chosen(table, of, stages, at, self.ordered) {
            Ok(made) => return made,
            Err(table) => table,
        };
        let (mut table, names) = self.elements(table, of, "mv-apply", at);
        let Some(mut own) = names else { return table };
        table.plan = table.plan.at(self.s.place(at), self.s.via());
        for stage in stages {
            let at = self.s.place(stage.at);
            table = match &stage.is {
                Does::Extend(items) => {
                    let columns = items.iter().filter_map(|item| match &item.gives {
                        Gives::Named(name, _) => Some(name.clone()),
                        _ => None,
                    });
                    own.extend(columns);
                    self.stage(stage, table, self.ordered)
                }
                Does::Project(items) => {
                    let (table, items, mut gone) =
                        self.over(table, |kql, row| kql.items(items, row));
                    let gives = |name: &String| items.iter().any(|item| item.name == *name);
                    gone.extend(own.drain(..).filter(|name| !gives(name)));
                    Self::given(table, items, gone)
                }
                _ => self.stage(stage, table, self.ordered),
            };
            table.plan = table.plan.at(at, self.s.via());
            table.plan = self.s.eased(table.plan);
        }
        // No stage here sorts: the elements are in the order of their rows.
        table
    }

    /// `mv-apply … on (…)`: a pipeline over the elements of each row's lists.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    // unproved(pending #5243)
    pub(super) fn applied(
        &mut self,
        table: Table,
        of: &Expand,
        stages: &Vec<Stage>,
        written: &[Name],
        at: ByteSpan,
    ) -> Table {
        if self.is_row_by_row(&table, of, stages) {
            return self.applied_row_by_row(table, of, stages, at);
        }
        let mut table = Self::let_go(table, true);
        let index = &of.index;
        // The lists, and what the inner pipeline can name of the row around it.
        let mut params = Vec::new();
        let mut columns: Columns = Vec::new();
        let mut cells = Vec::new();
        let mut lists = Vec::new();
        let mut gone = Vec::new();
        // The parameters that are set to a column read as it stands, and those set to
        // elements that tell a list of one.
        let mut read = Vec::new();
        let mut exact = Vec::new();
        for (made, to) in self.read_lists(&table, &table.copies, of, false) {
            let Some(made) = made else { continue };
            if table.find(&made.name).is_some() || made.plain {
                gone.push(made.name.clone());
            }
            let param = format!("row::{}", made.name);
            cells.push(whole_list(Term::param(&param)));
            let (term, _) = held::with_lists(made.term, &table.copies);
            if is_exact(term.draft()) {
                exact.push(param.clone());
            }
            params.push((param, elements_of(term)));
            columns.push((made.name.clone(), Type::Dyn));
            lists.push((made.name, to));
        }
        // A `*` over no elements gives null for each column of the row too.
        let all: Vec<String> = if stages.iter().any(takes_every_column) {
            table.columns.iter().map(|(name, _)| name.clone()).collect()
        } else {
            Vec::new()
        };
        let is_written = |name: &str| written.iter().any(|one| one.text == name);
        let mentioned: Vec<&str> = written
            .iter()
            .filter(|one| {
                table.find(&one.text).is_some()
                    || (table.open
                        && matches!(one.stands, Stands::Nothing)
                        && self.catalog.function(&one.text).is_none())
            })
            .map(|one| one.text.as_str())
            .chain(
                all.iter()
                    .map(String::as_str)
                    .filter(|name| !is_written(name)),
            )
            .filter(|name| !columns.iter().any(|(n, _)| n == name))
            .collect();
        // The columns of the row that the pipeline has with their lists.
        let mut whole = Vec::new();
        for name in mentioned {
            let ty = table.find(name).unwrap_or(Type::Unknown);
            let param = format!("row::{name}");
            cells.push(Term::param(&param));
            let field = Term::field(name, None);
            // A column of lists comes back from the pipeline as it stood.
            let (term, held) = held::with_lists(field, &table.copies);
            if held {
                read.push(param.clone());
                whole.push(name);
            }
            params.push((param, term));
            columns.push((name.to_owned(), ty));
        }
        let names = columns.iter().map(|(n, _)| n.clone()).collect();
        let one = Table::new(Plan::values(names, vec![cells]), columns, false);
        let mut expand = Vec::new();
        let mut then = Vec::new();
        // The lists whose elements the pipeline makes rows of again, or that are asked as a type.
        let mut kept = Vec::new();
        let mut rows = one;
        for name in whole {
            rows.copies.says(name, true);
        }
        for (name, to) in &lists {
            let is_later = of.later.contains(name);
            let from = if is_later || is_asked(*to) {
                let hidden = free_hidden(&rows, &[], name);
                kept.push((hidden.clone(), name.clone()));
                if is_later {
                    rows.copies.says(name, true);
                }
                hidden
            } else {
                name.clone()
            };
            expand.push((from, name.clone()));
            if let Some(to) = to
                && !to.is_loose()
            {
                let term = element_as(self.s.followed(), name, *to);
                then.push((name.clone(), term));
                rows.set(name, *to);
            }
        }
        // Named beside the row's own columns and the lists, so that the pipeline
        // reads a column whose name the query gives the number under that name.
        let taken = self.with_told(&table, of, index.as_ref());
        let number = number_name(&taken, &expand, index.as_ref());
        if let Some(number) = &number {
            rows.set(number, Type::Long);
        }
        if of.limit.is_some() {
            return self.unlowered("mv-apply", at, table, BoxRows::Any);
        }
        let rows = rows.with(|plan| each_kept(plan, expand, number.as_deref(), &kept, then));
        let made = self.stages(stages, rows, self.ordered);
        let made = Self::unordered(made);
        // An `apply` gives the row's value where the plan's is missing, and here null is the value.
        for (name, _) in &made.columns {
            let may_be = table.open || table.find(name).is_some();
            if may_be && !gone.contains(name) {
                gone.push(name.clone());
            }
        }
        table.columns.retain(|(n, _)| !gone.contains(n));
        // The row's own columns stay, but for the lists': the inner ones hide
        // those of the same name.
        let hidden: Vec<(String, Term)> = params;
        let outer = {
            let set: Vec<(String, Term)> = hidden
                .iter()
                .map(|(param, term)| (format!("param::{param}"), term.again()))
                .collect();
            let plan = table.plan.map(set);
            if gone.is_empty() {
                plan
            } else {
                plan.with("drop", list_of(&gone))
            }
        };
        let after: Vec<String> = hidden.iter().map(|(p, _)| format!("param::{p}")).collect();
        let params = hidden
            .iter()
            .map(|(param, _)| {
                let column = format!("param::{param}");
                let term = if exact.contains(param) {
                    held::elements_back(&column)
                } else if read.contains(param) {
                    Term::held(&column, None)
                } else {
                    Term::field(&column, None)
                };
                (param.clone(), term)
            })
            .collect();
        let mut columns = table.columns;
        // The columns of the row stand as they stood, and those of the pipeline as it made them.
        let mut copies = table.copies;
        for (name, ty) in made.columns {
            copies.forget(&name);
            let own = made.copies.source(&name) == name;
            copies.says(&name, own && made.copies.has_list(&name));
            match columns.iter_mut().find(|(n, _)| *n == name) {
                Some(column) => column.1 = ty,
                None => columns.push((name, ty)),
            }
        }
        let plan = outer.apply(params, made.plan, false).without(after);
        // Each row has its elements where it stands, so the order of the rows is the outer one.
        Table {
            order: table.order,
            copies,
            ..Table::new(plan, columns, table.open || made.open)
        }
    }
}

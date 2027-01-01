//! `mv-expand` and `mv-apply`.
//!
//! Verus: pending #5243

use super::columns::{list_of, reads_all};
use super::field_of;
use super::lists::{element_as, number_name};
use crate::form::{Constant, Plan, Predicate, Term};
use crate::kql::convert::{elements_of, is_exact, whole_list, whole_of};
use crate::kql::scalar::Row;
use crate::kql::tree::{Does, Expand, Gives, Name, Stage, Stands};
use crate::kql::types::{Columns, Table, Type};
use crate::kql::{Kql, tree};
use crate::words::{BoxRows, DropKeep, Maps};
use opentide_core::ByteSpan;

impl Kql<'_> {
    /// `mv-expand`.
    pub(super) fn expanded_rows(&mut self, table: Table, of: &Expand, at: ByteSpan) -> Table {
        if of.as_arrays {
            return self.unlowered("mv-expand", at, table, BoxRows::Any);
        }
        self.elements(table, of, "mv-expand", at).0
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
        // Every list is read before any of them is replaced.
        let mut copies = std::mem::take(&mut table.copies);
        // And each is read of the row as it came: the type that one is given is that
        // of its elements, not of the list that another names.
        let mut read = Vec::new();
        for (item, to) in &of.lists {
            read.push((self.items([item], &mut Row::of(&table)).pop(), *to));
        }
        for (n, (made, to)) in read.into_iter().enumerate() {
            let Some(made) = made else { continue };
            if stage == "mv-apply" && names.contains(&made.name) {
                // Two lists of one name: no page says which one the name reads.
                table.copies = copies;
                return (self.unlowered(stage, at, table, BoxRows::Any), None);
            }
            names.push(made.name.clone());
            // A column as the event has it: read as a value, a list of one is
            // its element, and a bag has a row for each of its keys. A copy of one
            // was read as a value, so what it copies is asked.
            // To `mv-apply` an element that was a list of one is one row, whatever it is.
            let column = field_of(&made.term);
            let column = column.filter(|name| stage == "mv-expand" || copies.has_list(name));
            let from = if let Some(column) = column {
                copies.source(column).to_owned()
            } else {
                let hidden = format!("list::{}", n + 1);
                let list = if stage == "mv-expand" || is_exact(made.term.draft()) {
                    made.term
                } else {
                    whole_list(elements_of(made.term))
                };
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
        for name in &names {
            copies.forget(name);
        }
        table.copies = copies;
        // The columns have the lists by now, as the number's name asks.
        let number = number_name(&table.columns, &expand, index.as_ref());
        let place = number
            .clone()
            .or_else(|| most.map(|_| "index::1".to_owned()));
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
                Some(name) => plan.with("index", name.as_str()),
                None => plan,
            };
            let plan = match (most, &place) {
                (Some(most), Some(name)) => plan.filter(Predicate::test(
                    Term::field(name, None),
                    crate::form::Op::Lt,
                    vec![Term::constant(Constant::Int(most))],
                    // What no list gave an element is one row, with the number 0.
                    crate::words::Truth::True,
                )),
                _ => plan,
            };
            match (then.is_empty(), gone.is_empty()) {
                (true, true) => plan,
                (true, false) => plan.without(gone),
                (false, true) => plan.map(then),
                (false, false) => plan.map(then).with("drop", list_of(&gone)),
            }
        });
        (table, Some(names))
    }

    /// Whether what `mv-apply` does with each element depends on that element and
    /// its row alone, and can be done where the element stands beside the row: any
    /// `where` and `extend`, and one `project`.
    // unproved(pending #5243)
    fn is_row_by_row(&self, table: &Table, of: &Expand, stages: &[Stage]) -> bool {
        // These read the elements around one.
        let around =
            |name: &String| matches!(name.as_str(), "prev" | "next") || name.starts_with("row_");
        if self.names.iter().any(around) {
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
                Does::Where(_) => {}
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
        Self::without_order(table)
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
        let mut table = Self::unordered(table);
        let index = &of.index;
        // The lists, and what the inner pipeline can name of the row around it.
        let mut params = Vec::new();
        let mut columns: Columns = Vec::new();
        let mut cells = Vec::new();
        let mut lists = Vec::new();
        let mut gone = Vec::new();
        for (item, to) in &of.lists {
            let mut made = self.items([item], &mut Row::of(&table));
            let Some(made) = made.pop() else { continue };
            if columns.iter().any(|(name, _)| *name == made.name) {
                // Two lists of one name: no page says which one the name reads.
                return self.unlowered("mv-apply", at, table, BoxRows::Any);
            }
            if table.find(&made.name).is_some() || made.plain {
                gone.push(made.name.clone());
            }
            let param = format!("row::{}", made.name);
            cells.push(whole_list(Term::param(&param)));
            params.push((param, elements_of(made.term)));
            columns.push((made.name.clone(), Type::Dyn));
            lists.push((made.name, *to));
        }
        let mentioned: Vec<&str> = written
            .iter()
            .filter(|one| {
                table.find(&one.text).is_some()
                    || (table.open
                        && matches!(one.stands, Stands::Nothing)
                        && self.catalog.function(&one.text).is_none())
            })
            .map(|one| one.text.as_str())
            .filter(|name| !columns.iter().any(|(n, _)| n == name))
            .collect();
        for name in mentioned {
            let ty = table.find(name).unwrap_or(Type::Unknown);
            let param = format!("row::{name}");
            cells.push(Term::param(&param));
            params.push((param, Term::field(name, None)));
            columns.push((name.to_owned(), ty));
        }
        let names = columns.iter().map(|(n, _)| n.clone()).collect();
        let one = Table::new(Plan::values(names, vec![cells]), columns, false);
        let mut expand = Vec::new();
        let mut then = Vec::new();
        let mut rows = one;
        for (name, to) in &lists {
            expand.push((name.clone(), name.clone()));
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
        let number = number_name(&table.columns, &expand, index.as_ref());
        if let Some(number) = &number {
            rows.set(number, Type::Long);
        }
        if of.limit.is_some() {
            return self.unlowered("mv-apply", at, table, BoxRows::Any);
        }
        let rows = rows.with(|plan| {
            let plan = plan.expand(expand, DropKeep::Keep, DropKeep::Drop, Maps::Entries);
            let plan = match &number {
                Some(number) => plan.with("index", number.as_str()),
                None => plan,
            };
            if then.is_empty() {
                plan
            } else {
                plan.map(then)
            }
        });
        let made = self.stages(stages, rows, self.ordered);
        let made = Self::unordered(made);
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
            .map(|(param, _)| (param.clone(), Term::field(&format!("param::{param}"), None)))
            .collect();
        let mut columns = table.columns;
        for (name, ty) in made.columns {
            match columns.iter_mut().find(|(n, _)| *n == name) {
                Some(column) => column.1 = ty,
                None => columns.push((name, ty)),
            }
        }
        let plan = outer.apply(params, made.plan, false).without(after);
        Table::new(plan, columns, table.open || made.open)
    }
}

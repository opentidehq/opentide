//! Tables' sources: a name, a call, `print`, `datatable`, `range`, `externaldata`, `search`, and what a
//! `let` of a table or a function stands for.
//!
//! Verus: pending #5243

use super::{Item, TABLE};
use crate::form::{Argument as BoxArgument, Boxed, Constant, Plan, Term, Why};
use crate::kql::convert::{custom, one_row, text_of, unset, whole_of};
use crate::kql::scalar::Row;
use crate::kql::tree::{
    Argument, Body, Call, Expr, Gives, Of, Primary, Says, Search, Source, Stands, Tabular,
};
use crate::kql::types::{Columns, Table, Type};
use crate::kql::{Held, Kql, Made, tree};
use crate::words::BoxRows;
use opentide_core::ByteSpan;
use opentide_kql::{Dialect, catalog};

/// A text column, `""` where a row has none.
fn text_or_empty(column: &str) -> Term {
    Term::call("coalesce", vec![Term::field(column, None), Term::text("")])
}

impl Kql<'_> {
    /// A table nobody can make of the query's text.
    pub(super) fn no_table(&mut self, name: &str, at: ByteSpan) -> Table {
        let of = Boxed::new(name, Why::Unsupported, self.whole_text(at));
        let plan = Plan::boxed(of, Vec::new(), BoxRows::Any).at(self.s.place(at), self.s.via());
        Self::nowhere(plan)
    }

    pub(super) fn source(&mut self, of: &Source) -> Table {
        if self.level >= crate::kql::MOST_LEVELS {
            self.s.too_large(of.at);
            return self.no_table("a table this deep", of.at);
        }
        self.level += 1;
        let place = self.s.place(of.at);
        let mut table = self.primary(of);
        table.plan = table.plan.at(place, self.s.via());
        self.level -= 1;
        table
    }

    /// What a pipeline begins with, or a leg of a `union`.
    pub(super) fn primary(&mut self, of: &Source) -> Table {
        let at = of.at;
        match &of.is {
            Primary::Named(name) => self.table_named(&name.text, name.at, &name.stands),
            Primary::Elsewhere(name, table) => self.events(name, table),
            Primary::Of(inner) => self.tabular(inner),
            Primary::Print(items) => self.printed(items),
            Primary::PrintsSeveral => {
                let one = Table::new(one_row(), Vec::new(), false).sourced();
                self.unlowered("print", at, one, BoxRows::Any)
            }
            Primary::Union(union) => self.union(union, None, at),
            Primary::Written(columns, values) => self.written(columns, values, at),
            Primary::External(columns, files) => self.external(columns, files, at),
            Primary::Points(name, from, to, step) => self.points(name, [from, to, step], at),
            Primary::Call(of) | Primary::Qualified(of) => match of.call() {
                Some(call) => self.table_call(call),
                None => self.no_table("a call", of.at),
            },
            Primary::Once(body) => {
                let mut table = self.tabular(body);
                let name = format!("materialize::{}", self.number());
                table.plan = self.s.plan(&name, table.plan, true);
                table.split.clear();
                table
            }
            Primary::Search(search) => self.search(search, at),
            Primary::Value(value) => self.value_table(value),
            Primary::Unread(name) => self.no_table(name, at),
        }
    }

    /// `print`: one row, of its items.
    fn printed(&mut self, of: &[tree::Item]) -> Table {
        let one = Table::new(one_row(), Vec::new(), false).sourced();
        let mut items = Vec::new();
        for (n, item) in of.iter().enumerate() {
            let mut row = Row::nothing();
            let default = format!("print_{n}");
            items.push(match &item.gives {
                Gives::Named(name, value) => self.assignment(name, value.as_ref(), &mut row),
                Gives::Unnamed(of) => {
                    let (term, ty) = self.term(of, &mut row);
                    Item {
                        name: default,
                        term,
                        ty,
                        plain: false,
                    }
                }
                Gives::Several(..) => self.whole_item(item.at, &default),
            });
        }
        Self::projected(one, items)
    }

    /// `externaldata`: a table by the name of its file.
    fn external(&mut self, columns: &[(String, Type)], files: &[Expr], at: ByteSpan) -> Table {
        let name = match files {
            [] => Some("externaldata".to_owned()),
            [file] => {
                let (term, _) = self.term(file, &mut Row::nothing());
                text_of(&term).filter(|n| !n.is_empty()).map(str::to_owned)
            }
            _ => None,
        };
        let Some(name) = name else {
            // A reference has the name of one file.
            return self.no_table("externaldata", at);
        };
        let names = columns.iter().map(|(n, _)| n.clone()).collect();
        let table = Table::new(Plan::reference(&name, names), columns.to_vec(), false);
        self.never_missing(table.sourced())
    }

    /// A value, or the name of a table in parentheses, where a table stands.
    fn value_table(&mut self, value: &Expr) -> Table {
        if let Some(table) = self.table_of(value) {
            return table;
        }
        let (term, ty) = self.term(value, &mut Row::nothing());
        let one = Table::new(one_row(), Vec::new(), false).sourced();
        let name = "print_0".to_owned();
        Self::projected(
            one,
            vec![Item {
                name,
                term,
                ty,
                plain: false,
            }],
        )
    }

    /// `search` and `find` at the beginning of a pipeline.
    pub(super) fn search(&mut self, of: &Search, at: ByteSpan) -> Table {
        let operator = if of.finds { "find" } else { "search" };
        let table = self.searched_tables(&of.tables, (operator, of.tagged), at);
        let found = match &of.asks {
            Some(predicate) => self.searched(table, predicate, of.exact),
            None => table,
        };
        let tag = || of.tag.clone().unwrap_or_else(|| "source_".to_owned());
        let found = if of.finds {
            found.with_column(&tag(), Term::field(TABLE, None), Type::Str)
        } else {
            found
        };
        let Some(columns) = of.gives.as_ref().filter(|columns| !columns.is_empty()) else {
            return found;
        };
        let mut columns = columns.clone();
        if of.finds {
            columns.insert(0, (tag(), Type::Str));
        }
        let items = columns
            .into_iter()
            .map(|(name, ty)| {
                let from = found.find(&name).unwrap_or(Type::Unknown);
                let term = Term::field(&name, None);
                if ty == Type::Unknown || ty == from {
                    return Item {
                        name,
                        term,
                        ty: from,
                        plain: true,
                    };
                }
                let term = self.converted(term, from, ty);
                Item {
                    name,
                    term,
                    ty,
                    plain: false,
                }
            })
            .collect();
        Self::projected(found, items)
    }

    /// An expression as a table, where it is one.
    pub(in crate::kql) fn table_of(&mut self, of: &Expr) -> Option<Table> {
        match &of.says {
            Says::Name(name) => {
                let value = match &name.stands {
                    Stands::Given(number) => matches!(self.held(*number), Some(Held::Value(..))),
                    Stands::Let(one) => match one.of {
                        Of::Value(_) => !self.is_table(&name.text, &name.stands),
                        Of::Unset(_) => true,
                        Of::Table(_) | Of::Function(_) => false,
                    },
                    Stands::Nothing => false,
                };
                (!value).then(|| self.table_named(&name.text, name.at, &name.stands))
            }
            Says::Call(call) | Says::Not(call) if self.gives_table(call) => {
                Some(self.table_call(call))
            }
            _ => None,
        }
    }

    /// Whether a name stands for a table.
    pub(in crate::kql) fn is_table(&self, name: &str, stands: &Stands) -> bool {
        self.kinds(|kinds| kinds.is_table(name, stands))
    }

    pub(super) fn gives_table(&self, call: &Call) -> bool {
        self.kinds(|kinds| kinds.gives_table(&call.name, &call.stands))
    }

    /// Whether what stands where a table does may give one, where it is a call.
    pub(in crate::kql) fn may_be_table(&self, of: &Expr) -> bool {
        of.call()
            .is_none_or(|call| self.kinds(|kinds| kinds.may_be_table(&call.name, &call.stands)))
    }

    /// The table a name stands for: a `let`, or a table of the workspace.
    pub(in crate::kql) fn table_named(
        &mut self,
        name: &str,
        at: ByteSpan,
        stands: &Stands,
    ) -> Table {
        match stands {
            Stands::Given(number) => match self.held(*number) {
                Some(Held::Rows(plan, columns, open)) => {
                    Table::new(plan.again(), columns.clone(), *open)
                }
                Some(Held::Value(term, _)) => {
                    let term = term.again();
                    Self::not_a_table(name, term)
                }
                // An `as` whose rows are not made: its stage is a box, or an
                // argument written after this one is made first.
                None => self.no_table(name, at),
            },
            Stands::Let(one) => match &one.of {
                Of::Table(value) => self.made_table(one, value, at),
                Of::Value(value) => {
                    self.uses(one.at);
                    if !self.may_expand() {
                        self.s.too_large(at);
                        return self.too_many(&one.name, at, Vec::new());
                    }
                    self.enter(&format!("let::{name}"), at);
                    let table = match self.table_of(value) {
                        Some(table) => table,
                        None => self.no_table(name, value.outer),
                    };
                    self.s.leave();
                    table
                }
                Of::Function(_) => self.table_function(name, at, &[], None, stands),
                Of::Unset(_) => Self::not_a_table(name, unset(&one.name)),
            },
            Stands::Nothing => self.of_workspace(name),
        }
    }

    /// The table of a `let`: made at its first use, and read by its name after.
    fn made_table(&mut self, one: &tree::Let, value: &Tabular, at: ByteSpan) -> Table {
        let name = one.name.as_str();
        self.uses(one.at);
        if let Some(made) = self.made_of(one) {
            let mut table = Table::new(Plan::named(&made.plan), made.columns.clone(), made.open);
            table.order.clone_from(&made.order);
            table.split.clone_from(&made.split);
            table.copies.clone_from(&made.copies);
            return table;
        }
        if !self.may_expand() {
            self.s.too_large(at);
            return self.too_many(name, at, Vec::new());
        }
        // What it stands for is in no expansion but those its `let` is in.
        let kept = self.s.step_out(self.depth(one));
        let mut table = self.tabular(value);
        self.s.step_in(kept);
        let mut plan = format!("let::{name}");
        if self.s.has_plan(&plan) {
            plan = format!("let::{name}::{}", self.number());
        }
        table.plan = self.s.plan(&plan, table.plan, false);
        let made = Made {
            plan,
            columns: table.columns.clone(),
            open: table.open,
            order: table.order.clone(),
            split: table.split.clone(),
            copies: table.copies.clone(),
        };
        self.made.push((one.at.start, made));
        table
    }

    /// A value where a table stands.
    fn not_a_table(name: &str, value: Term) -> Table {
        let of = Boxed::new(name, Why::Unsupported, vec![BoxArgument::Of(value)]);
        Self::nowhere(Plan::boxed(of, Vec::new(), BoxRows::Any))
    }

    /// A name that the query gives to nothing.
    fn of_workspace(&mut self, name: &str) -> Table {
        if self.catalog.asim_parser(name).is_some() {
            return self.parser(name, Vec::new());
        }
        self.events(name, name)
    }

    fn too_many(&mut self, name: &str, at: ByteSpan, inputs: Vec<Plan>) -> Table {
        // It is a function or a `let` of the query, or no name of one.
        let mut of = self.called(at);
        of.extend(self.definitions(name, usize::MAX));
        let of = Boxed::new(name, Why::Unsupported, of);
        let plan = Plan::boxed(of, inputs, BoxRows::Any).at(self.s.place(at), self.s.via());
        Self::nowhere(plan)
    }

    /// The events of a table: `name` as the query writes it, `table` its own.
    pub(super) fn events(&mut self, name: &str, table: &str) -> Table {
        let known: Vec<(String, Type)> = if table.contains('*') {
            Vec::new()
        } else {
            self.catalog
                .columns_for_table(table)
                .into_iter()
                .map(|c| {
                    let ty = c.type_name.as_deref().map_or(Type::Unknown, Type::named);
                    (c.name.to_string(), ty)
                })
                .collect()
        };
        let open = known.is_empty() || table.ends_with("_CL");
        let mut columns: Columns = Vec::with_capacity(known.len());
        for (name, ty) in known {
            if !columns.iter().any(|(n, _)| *n == name) {
                columns.push((name, ty));
            }
        }
        // The columns every table has are the module's own.
        let clock = match self.catalog.profile {
            Dialect::Defender if columns.iter().any(|(n, _)| n == "Timestamp") => "Timestamp",
            _ => "TimeGenerated",
        };
        let mut set = Vec::new();
        let has = |columns: &[(String, Type)], name: &str| columns.iter().any(|(n, _)| n == name);
        for (own, of, ty) in [(clock, "$time", Type::Time), ("Type", "$source", Type::Str)] {
            if self.names.contains(own) && (open || has(&columns, own)) {
                set.push((own.to_owned(), Term::field(of, None)));
                if !has(&columns, own) {
                    columns.push((own.to_owned(), ty));
                }
            }
        }
        if open {
            // The names differ from each other, so each is looked for only among
            // the columns from before them, not among all that they add.
            let before = columns.len();
            for name in &self.names {
                let ty = custom(name);
                if ty != Type::Unknown && !has(&columns[..before], name) && name.contains('_') {
                    columns.push((name.clone(), ty));
                }
            }
        }
        if open && !table.contains('*') {
            self.s.used(format!("columns::{table}"));
        }
        for (column, ty) in &columns {
            if *ty == Type::Str && self.names.contains(column) && column != "Type" {
                set.push((column.clone(), text_or_empty(column)));
            }
        }
        let plan = Plan::source(&[name.to_owned()]);
        let plan = if set.is_empty() { plan } else { plan.map(set) };
        Table::new(plan, columns, open).sourced()
    }

    /// The same table, each text the query names being `""` where there is none.
    pub(super) fn never_missing(&self, table: Table) -> Table {
        let set: Vec<(String, Term)> = table
            .columns
            .iter()
            .filter(|(name, ty)| *ty == Type::Str && self.names.contains(name))
            .map(|(name, _)| (name.clone(), text_or_empty(name)))
            .collect();
        if set.is_empty() {
            table
        } else {
            table.with(|plan| plan.map(set))
        }
    }

    /// The rows of an ASIM parser, a function of the workspace: nobody's text
    /// defines it here, but its columns are its schema's.
    pub(super) fn parser(&mut self, name: &str, args: Vec<BoxArgument>) -> Table {
        let columns: Columns = catalog::asim()
            .schema_of(name)
            .map(|(_, schema)| {
                schema
                    .columns
                    .iter()
                    .map(|c| (c.name.clone(), Type::named(&c.type_name)))
                    .collect()
            })
            .unwrap_or_default();
        let plan = Plan::boxed(
            Boxed::new(name, Why::Unresolved, args),
            Vec::new(),
            BoxRows::Any,
        );
        self.s.used(format!("function::{name}"));
        self.never_missing(Table::new(plan, columns, true).sourced())
    }

    /// A call that gives a table.
    fn table_call(&mut self, of: &Call) -> Table {
        let at = of.at;
        let name = of.name.as_str();
        if of.stands.function().is_some() {
            return self.table_function(name, at, &of.args, None, &of.stands);
        }
        let mut given = Vec::new();
        for arg in &of.args {
            match arg {
                Argument::Named(named, value, _) => {
                    if let Some(value) = value {
                        let (term, _) = self.term(value, &mut Row::nothing());
                        given.push(BoxArgument::Named(named.clone(), term));
                    }
                }
                Argument::Of(value) => {
                    let (term, _) = self.term(value, &mut Row::nothing());
                    given.push(BoxArgument::Of(term));
                }
                other => {
                    given.extend(self.whole_text(other.at()));
                }
            }
        }
        let first = match given.first() {
            Some(BoxArgument::Of(term)) => text_of(term).map(str::to_owned),
            _ => None,
        };
        match (name, first) {
            ("table", Some(table)) => self.table_named(&table, at, of.reach.find(&table)),
            ("_GetWatchlist", Some(alias)) => {
                // Its columns are the tenant's: any name here that is nothing else.
                let columns: Vec<String> = self
                    .names
                    .iter()
                    .filter(|n| {
                        self.catalog.function(n).is_none()
                            && self.catalog.table(n).is_none()
                            && !self.bound.contains(*n)
                            && !matches!(n.as_str(), "_GetWatchlist" | "kind" | "SearchKey")
                    })
                    .cloned()
                    .chain(["SearchKey".to_owned()])
                    .collect();
                self.s.used(format!("columns::watchlist::{alias}"));
                Table::new(
                    Plan::reference(&format!("watchlist::{alias}"), columns),
                    Vec::new(),
                    true,
                )
                .sourced()
            }
            _ if self.catalog.asim_parser(name).is_some() => self.parser(name, given),
            _ => {
                let why = if self.catalog.function(name).is_some() {
                    Why::Unsupported
                } else {
                    self.s.used(format!("function::{name}"));
                    Why::Unresolved
                };
                let plan = Plan::boxed(Boxed::new(name, why, given), Vec::new(), BoxRows::Any)
                    .at(self.s.place(at), self.s.via());
                Self::nowhere(plan)
            }
        }
    }

    /// A function the query defines, as a table. With `piped`, the table before
    /// `invoke` is its first argument.
    pub(super) fn table_function(
        &mut self,
        name: &str,
        at: ByteSpan,
        args: &[Argument],
        piped: Option<Table>,
        stands: &Stands,
    ) -> Table {
        let before: Vec<Plan> = piped.iter().map(|t| t.plan.again()).collect();
        let entered = if self.is_too_much() {
            None
        } else {
            self.entered(args, piped, stands, &Row::nothing())
        };
        let Some(function) = entered else {
            return self.too_many(name, at, before);
        };
        if !self.may_expand() {
            self.s.too_large(at);
            return self.too_many(name, at, before);
        }
        self.enter(name, at);
        let mut table = match &function.body {
            Body::Table(body) => self.tabular(body),
            Body::Value(body) => match self.table_of(body) {
                Some(table) => table,
                None => self.too_many(name, at, before),
            },
            Body::Nothing => self.too_many(name, at, before),
        };
        if function.is_view {
            // To Kusto, a view's `union` is not one with the `union` around it.
            table.split.clear();
        }
        self.s.leave();
        self.takes_all_of(table.plan.draft());
        table
    }

    /// `datatable (…) […]`.
    pub(super) fn written(
        &mut self,
        columns: &[(String, Type)],
        values: &[Expr],
        at: ByteSpan,
    ) -> Table {
        // Kusto refuses a column that is declared twice, and one without a name.
        if columns.iter().any(|(n, _)| n.is_empty())
            || (columns.iter().enumerate())
                .any(|(i, (n, _))| columns[..i].iter().any(|(c, _)| c == n))
        {
            return self.no_table("datatable", at);
        }
        // Rows are full ones, or Kusto refuses the table.
        if !values.len().is_multiple_of(columns.len().max(1)) {
            return self.no_table("datatable", at);
        }
        let rows = values
            .chunks(columns.len().max(1))
            .map(|row| {
                row.iter()
                    .zip(columns)
                    .map(|(value, (_, ty))| {
                        let (term, from) = self.term(value, &mut Row::nothing());
                        self.converted(term, from, *ty)
                    })
                    .collect()
            })
            .collect();
        let names = columns.iter().map(|(n, _)| n.clone()).collect();
        Table::new(Plan::values(names, rows), columns.to_vec(), false).sourced()
    }

    /// `range x from a to b step c`, its points written out where they are few.
    pub(super) fn points(&mut self, name: &str, of: [&Expr; 3], at: ByteSpan) -> Table {
        let mut row = Row::nothing();
        let [from, to, step] = of.map(|e| self.term(e, &mut row));
        let ty = from.1;
        if let (Some(a), Some(b), Some(by)) =
            (whole_of(&from.0), whole_of(&to.0), whole_of(&step.0))
            && by > 0
            && (b.saturating_sub(a)) / by < 10_000
        {
            let mut rows = Vec::new();
            let mut at = a;
            while at <= b {
                rows.push(vec![Term::constant(Constant::Int(at))]);
                match at.checked_add(by) {
                    Some(next) => at = next,
                    None => break,
                }
            }
            return Table::new(
                Plan::values(vec![name.to_owned()], rows),
                vec![(name.to_owned(), ty)],
                false,
            );
        }
        let args = [from, to, step]
            .into_iter()
            .map(|(t, _)| BoxArgument::Of(t))
            .collect();
        let plan = Plan::boxed(
            Boxed::new("range", Why::Unsupported, args),
            Vec::new(),
            BoxRows::Any,
        )
        .sets(vec![name.to_owned()])
        .at(self.s.place(at), self.s.via());
        Table::new(plan, vec![(name.to_owned(), ty)], false)
    }
}

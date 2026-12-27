//! Tables: a pipeline as a plan, stage by stage.
//!
//! Verus: pending #5243

use std::collections::BTreeSet;
use std::rc::Rc;

use opentide_core::ByteSpan;
use opentide_kql::{Dialect, catalog};

use super::aggregate::Found;
use super::scalar::{Row, custom, elements_of, is_exact, text_of, whole_list, whole_of};
use super::tree::{
    Argument, Body, Call, Column, Does, Expand, Expr, Gives, Join, Keeps, Name, Of, Parse, Piece,
    Primary, Says, Search, Sort, Source, Stage, Stands, Tabular, Union,
};
use super::types::{Columns, Table, Type, order_of};
use super::{Held, Kql, Made, copies, tree};
use crate::form::{
    Agg, Aggregate, Argument as BoxArgument, Boxed, Constant, Frame, From, Keys, Limit, Order,
    Plan, Predicate, Term, Why, under,
};
use crate::words::{BoxRows, Dir, DropKeep, JoinKind, Maps, MissingKey, OnEmpty, Place};

/// Why a sort is not in a module.
const NO_ORDER: &str = "the order of the rows changes no alert, and nothing after it reads it";

/// A column an item of a list gives: its name, its value, its type, and whether
/// it is only a column of the input under its own name.
pub(super) struct Item {
    pub(super) name: String,
    pub(super) term: Term,
    pub(super) ty: Type,
    pub(super) plain: bool,
}

/// A name nobody has yet: itself, or with the first number that makes it one.
fn fresh(name: &str, taken: impl Fn(&str) -> bool) -> String {
    if !taken(name) {
        return name.to_owned();
    }
    let mut n = 1_usize;
    loop {
        let one = format!("{name}{n}");
        if !taken(&one) {
            return one;
        }
        n += 1;
    }
}

/// A column of a `union` that has one name and several types in its legs, for
/// one of those types.
struct Split {
    of: String,
    ty: Type,
    /// Its name after the `union`.
    now: String,
}

/// Those columns. A name that a leg has already, one of `before`, gets a number.
fn by_type(all: &[(String, Vec<Type>)], before: &[String]) -> Vec<Split> {
    let taken = |name: &str| before.iter().any(|n| n == name);
    all.iter()
        .filter(|(_, types)| types.len() > 1)
        .flat_map(|(of, types)| types.iter().map(move |ty| (of, *ty)))
        .map(|(of, ty)| Split {
            of: of.clone(),
            ty,
            now: fresh(&format!("{of}_{}", ty.name()), taken),
        })
        .collect()
}

/// What a leg of a `union` sets, and what it then drops, for its columns to have
/// the names they have after it. `all` are the columns the `union` keeps.
fn renamed_by_type(
    leg: &Table,
    all: &[(String, Vec<Type>)],
    split: &[Split],
) -> (Vec<(String, Term)>, Vec<String>) {
    let mut set = Vec::new();
    let mut gone = Vec::new();
    for (now, ty) in &leg.columns {
        let was = leg.before(now);
        if !all.iter().any(|(name, _)| name == was) {
            // `kind=inner` leaves it out.
            continue;
        }
        let mut named = split.iter().filter(|one| one.of == was).peekable();
        let to = if named.peek().is_none() {
            was
        } else if let Some(one) = named.find(|one| one.ty == *ty) {
            one.now.as_str()
        } else {
            // Of a type nobody knows, it is neither. Under its old name, a later
            // stage would take it for a column of that name.
            gone.push(now.clone());
            continue;
        };
        if to != now {
            set.push((to.to_owned(), Term::field(now, None)));
            gone.push(now.clone());
        }
    }
    (set, gone)
}

/// The column of a `search` that says which table a row is of.
pub(super) const TABLE: &str = "$table";

/// The columns `FileProfile` adds, as its page lists them
/// (<https://learn.microsoft.com/defender-xdr/advanced-hunting-fileprofile-function>).
const PROFILE: &[(&str, Type)] = &[
    ("SHA1", Type::Str),
    ("SHA256", Type::Str),
    ("MD5", Type::Str),
    ("FileSize", Type::Long),
    ("GlobalPrevalence", Type::Long),
    ("GlobalFirstSeen", Type::Time),
    ("GlobalLastSeen", Type::Time),
    ("Signer", Type::Str),
    ("Issuer", Type::Str),
    ("SignerHash", Type::Str),
    ("IsCertificateValid", Type::Bool),
    ("IsRootSignerMicrosoft", Type::Bool),
    ("SignatureState", Type::Str),
    ("IsExecutable", Type::Bool),
    ("ThreatName", Type::Str),
    ("Publisher", Type::Str),
    ("SoftwareName", Type::Str),
    ("ProfileAvailability", Type::Str),
];

impl Kql<'_> {
    /// A pipeline.
    pub(super) fn tabular(&mut self, of: &Tabular) -> Table {
        let table = self.source(&of.source);
        self.stages(&of.stages, table)
    }

    /// The stages after a table.
    pub(super) fn stages(&mut self, of: &[Stage], mut table: Table) -> Table {
        let wanted = Rc::new(copies::wanted(of));
        for stage in of {
            if self.is_too_much() {
                return table;
            }
            let at = self.s.place(stage.at);
            table = Self::let_go(table, false);
            table.copies.want(&wanted);
            if let Does::As(name, number) = &stage.is {
                table = self.named_as(stage.at, name, *number, table);
                table.split.clear();
                continue;
            }
            table = self.stage(stage, table);
            // A function that ends in a `union` leaves one at the end as well.
            if !matches!(stage.is, Does::Union(_) | Does::Invoke(_)) {
                table.split.clear();
            }
            table.plan = table.plan.at(at, self.s.via());
            table.plan = self.s.eased(table.plan);
            self.takes_plans();
        }
        Self::let_go(table, true)
    }

    /// `as X`: the rows so far, which the stages after it read as `X`. It has a
    /// number where something may read it.
    fn named_as(&mut self, at: ByteSpan, name: &str, number: Option<usize>, table: Table) -> Table {
        self.s.leave_out(at, "it names the rows and changes none");
        let Some(number) = number else {
            return table;
        };
        let plan_name = format!("as::{name}::{}", self.number());
        let plan = self.s.plan(&plan_name, table.plan, true);
        let rows = Self::unordered(Table {
            plan: plan.again(),
            columns: table.columns.clone(),
            open: table.open,
            order: table.order.clone(),
            split: Vec::new(),
            copies: table.copies.clone(),
        });
        self.give(number, Held::Rows(rows.plan, rows.columns, rows.open));
        self.bound.insert(name.to_owned());
        Table { plan, ..table }
    }

    /// A table nobody can make of the query's text.
    fn no_table(&mut self, name: &str, at: ByteSpan) -> Table {
        let of = Boxed::new(name, Why::Unsupported, self.whole_text(at));
        let plan = Plan::boxed(of, Vec::new(), BoxRows::Any).at(self.s.place(at), self.s.via());
        Self::nowhere(plan)
    }

    fn source(&mut self, of: &Source) -> Table {
        if self.level >= super::MOST_LEVELS {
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
    fn primary(&mut self, of: &Source) -> Table {
        let at = of.at;
        match &of.is {
            Primary::Named(name) => self.table_named(&name.text, name.at, &name.stands),
            Primary::Elsewhere(name, table) => self.events(name, table),
            Primary::Of(inner) => self.tabular(inner),
            Primary::Print(items) => self.printed(items),
            Primary::PrintsSeveral => {
                let one = Table::new(super::scalar::one_row(), Vec::new(), false).sourced();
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
        let one = Table::new(super::scalar::one_row(), Vec::new(), false).sourced();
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
        let one = Table::new(super::scalar::one_row(), Vec::new(), false).sourced();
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
    fn search(&mut self, of: &Search, at: ByteSpan) -> Table {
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
    pub(super) fn table_of(&mut self, of: &Expr) -> Option<Table> {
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
    pub(super) fn is_table(&self, name: &str, stands: &Stands) -> bool {
        self.kinds(|kinds| kinds.is_table(name, stands))
    }

    fn gives_table(&self, call: &Call) -> bool {
        self.kinds(|kinds| kinds.gives_table(&call.name, &call.stands))
    }

    /// Whether what stands where a table does may give one, where it is a call.
    pub(super) fn may_be_table(&self, of: &Expr) -> bool {
        of.call()
            .is_none_or(|call| self.kinds(|kinds| kinds.may_be_table(&call.name, &call.stands)))
    }

    /// The table a name stands for: a `let`, or a table of the workspace.
    pub(super) fn table_named(&mut self, name: &str, at: ByteSpan, stands: &Stands) -> Table {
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
                Of::Unset(_) => Self::not_a_table(name, super::scalar::unset(&one.name)),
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
    fn events(&mut self, name: &str, table: &str) -> Table {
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
    fn never_missing(&self, table: Table) -> Table {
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
    fn parser(&mut self, name: &str, args: Vec<BoxArgument>) -> Table {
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
    fn table_function(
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
    fn written(&mut self, columns: &[(String, Type)], values: &[Expr], at: ByteSpan) -> Table {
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
    fn points(&mut self, name: &str, of: [&Expr; 3], at: ByteSpan) -> Table {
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

    /// The columns items give, each value reading the row before all of them.
    fn items<'i>(
        &mut self,
        of: impl IntoIterator<Item = &'i tree::Item>,
        row: &mut Row<'_>,
    ) -> Vec<Item> {
        let mut out: Vec<Item> = Vec::new();
        let mut count = 0_usize;
        for item in of {
            match &item.gives {
                Gives::Named(name, value) => {
                    out.push(self.assignment(name, value.as_ref(), row));
                }
                Gives::Unnamed(of) => {
                    let name = self.title(of, row);
                    let name = name.unwrap_or_else(|| unnamed(row, &mut count));
                    let (term, ty) = self.term(of, row);
                    // `tostring(a)` of a string is the column itself.
                    let plain = reads(&term, &name)
                        && (matches!(of.says, Says::Name(_)) || row.find(&name) == Some(ty));
                    out.push(Item {
                        name,
                        term,
                        ty,
                        plain,
                    });
                }
                Gives::Several(..) => {
                    let name = unnamed(row, &mut count);
                    let made = self.whole_item(item.at, &name);
                    out.push(made);
                }
            }
        }
        out
    }

    fn assignment(&mut self, name: &str, value: Option<&Expr>, row: &mut Row<'_>) -> Item {
        let (term, ty) = match value {
            Some(value) => self.term(value, row),
            None => (Term::constant(Constant::Missing), Type::Unknown),
        };
        // `d=d` is the column itself, and `d=todouble(d)` one of another type.
        let plain = reads(&term, name) && row.find(name) == Some(ty);
        Item {
            name: name.to_owned(),
            term,
            ty,
            plain,
        }
    }

    /// An item nobody lowers, as a box.
    fn whole_item(&mut self, at: ByteSpan, name: &str) -> Item {
        let mut whole = self.whole_text(at);
        whole.push(BoxArgument::Row);
        let boxed = Boxed::new("(a, b) =", Why::Unsupported, whole);
        let term = Term::boxed(boxed).at(self.s.place(at), self.s.via());
        Item {
            name: name.to_owned(),
            term,
            ty: Type::Unknown,
            plain: false,
        }
    }

    /// The name Kusto gives an expression that has none: a column's own,
    /// `d_a` for `d.a`, a call's as the catalogue says. `None` for `ColumnN`.
    pub(super) fn title(&self, of: &Expr, row: &Row<'_>) -> Option<String> {
        match &of.says {
            Says::Name(name) => Some(name.text.clone()),
            Says::Side(left, member) => {
                let side = if *left { "$left" } else { "$right" };
                Some(format!("{side}_{member}"))
            }
            Says::Member(object, member) => {
                let object = self.title(object, row)?;
                Some(format!("{object}_{member}"))
            }
            Says::Index(object, key) => {
                let object = self.title(object, row)?;
                let key = &key.literal()?.key;
                Some(format!("{object}_{key}"))
            }
            Says::Call(call) | Says::Not(call) => self.call_title(call, row),
            _ => None,
        }
    }

    /// The same of a call.
    fn call_title(&self, of: &Call, row: &Row<'_>) -> Option<String> {
        use opentide_kql::ColumnName;
        let name = of.name.as_str();
        let first = match of.args.first() {
            Some(Argument::Of(first)) => Some(first),
            _ => None,
        };
        let argument = || first.and_then(|a| self.title(a, row));
        if row.aggregates.is_some() && self.s.profile.row("aggregate", name).is_some() {
            let first = argument();
            if name == "percentile" {
                let Some(Argument::Of(at)) = of.args.get(1) else {
                    return None;
                };
                let at = self.text(at.outer).replace('.', "_");
                return Some(format!("percentile_{}_{at}", first.unwrap_or_default()));
            }
            return super::aggregate::aggregate_title(name, first);
        }
        let known = self.catalog.function(name)?;
        let alone = of.args.len() <= 1;
        let prefix = known.column_prefix.as_deref().unwrap_or(name);
        match known.column? {
            ColumnName::Argument => argument(),
            ColumnName::OnlyArgument if alone => argument(),
            ColumnName::OnlyArgument => None,
            ColumnName::NameAndArgument | ColumnName::PrefixAndArgument => {
                Some(format!("{prefix}_{}", argument().unwrap_or_default()))
            }
            ColumnName::Prefix => Some(prefix.to_owned()),
            ColumnName::ArgumentValue => first?.literal().map(|of| of.strings.clone()),
        }
    }

    /// A row with only what items give.
    fn projected(table: Table, items: Vec<Item>) -> Table {
        let mut keep: Vec<String> = table.order.iter().map(|(n, ..)| n.clone()).collect();
        let mut set = Vec::new();
        let mut columns: Columns = Vec::new();
        for item in items {
            let name = fresh(&item.name, |n| columns.iter().any(|(c, _)| c == n));
            columns.push((name.clone(), item.ty));
            // Set to itself, a column would lose a list of one.
            if name == item.name && reads(&item.term, &name) {
                keep.push(name);
            } else {
                set.push((name, item.term));
            }
        }
        let (order, mut copies) = (table.order, table.copies);
        let made = copies.made(&set);
        let held = copies.after(made, |name| keep.iter().any(|k| k == name));
        keep.extend(held);
        let mut out = Table::new(table.plan.project(set, keep), columns, false);
        (out.order, out.copies) = (order, copies);
        out
    }

    /// Something made while reading a table's rows; what it asked of the rows
    /// before and after is in new columns, which the caller drops.
    fn over<R>(
        &mut self,
        table: Table,
        make: impl FnOnce(&mut Self, &mut Row<'_>) -> R,
    ) -> (Table, R, Vec<String>) {
        let mut row = Row::of(&table);
        row.windows = Some(Vec::new());
        let result = make(self, &mut row);
        let windows = row.windows.take().unwrap_or_default();
        if windows.is_empty() {
            return (table, result, Vec::new());
        }
        let mut gone = Vec::new();
        let (mut whole, mut running) = (Vec::new(), Vec::new());
        for (name, agg, runs) in windows {
            gone.push(name);
            if runs {
                running.push(agg);
            } else {
                whole.push(agg);
            }
        }
        let by = table.order.clone();
        let order = || order_of(&by);
        let table = table.with(|mut plan| {
            if !whole.is_empty() {
                plan = plan.window(Keys::None, order(), Frame::All, whole);
            }
            if !running.is_empty() {
                plan = plan.window(Keys::None, order(), Frame::Rows(None, Some(0)), running);
            }
            plan
        });
        (table, result, gone)
    }

    /// Without the columns something was put in for a while.
    fn dropped(table: Table, gone: Vec<String>) -> Table {
        if gone.is_empty() {
            table
        } else {
            table.with(|plan| plan.without(gone))
        }
    }

    /// Without the columns that hold the order, and those that the query took away.
    pub(super) fn unordered(table: Table) -> Table {
        Self::without_order(Self::let_go(table, true))
    }

    /// Without the columns that hold the order.
    fn without_order(mut table: Table) -> Table {
        let order = std::mem::take(&mut table.order);
        Self::dropped(table, order.into_iter().map(|(n, ..)| n).collect())
    }

    /// Without the columns that are in the rows for a copy of them alone: all of
    /// them, or those that have no copy left.
    fn let_go(mut table: Table, all: bool) -> Table {
        let gone = table.copies.let_go(all);
        Self::dropped(table, gone)
    }

    /// A stage of which only its name is known: a box over the rows before.
    fn unlowered(&mut self, name: &str, at: ByteSpan, table: Table, rows: BoxRows) -> Table {
        let of = Boxed::new(name, Why::Unsupported, self.whole_text(at));
        let columns = match rows {
            BoxRows::Each | BoxRows::Some => table.columns.clone(),
            BoxRows::Any => Vec::new(),
        };
        let table = Self::unordered(table);
        let at = self.s.place(at);
        let plan = Plan::boxed(of, vec![table.plan], rows).at(at, self.s.via());
        Table::new(plan, columns, true)
    }

    fn stage(&mut self, of: &Stage, table: Table) -> Table {
        let at = of.at;
        match &of.is {
            Does::Where(predicate) => self.filtered(table, predicate.as_ref()),
            Does::Extend(items) => self.extended(table, items),
            Does::Serialize => {
                self.s.leave_out(at, "it changes no row");
                table
            }
            Does::Project(items) => {
                let (table, items, _) = self.over(table, |kql, row| kql.items(items, row));
                Self::projected(table, items)
            }
            Does::Fewer(keeps, columns) => self.fewer(table, columns, *keeps, at),
            Does::Reorder => {
                self.s
                    .leave_out(at, "the order of the columns changes no alert");
                table
            }
            Does::Rename(pairs) => self.renamed(table, pairs, at),
            Does::Count(name) => {
                let table = Self::unordered(table);
                let plan = table.plan.group(
                    Keys::None,
                    vec![Aggregate::new(name, Agg::Rows)],
                    OnEmpty::Row,
                );
                Table::new(plan, vec![(name.clone(), Type::Long)], false)
            }
            Does::Distinct(all, items) => self.distinct(table, *all, items, at),
            Does::Take(word, count) => {
                // Which rows a sample takes, no order says.
                let table = if word == "sample" {
                    Self::unordered(table)
                } else {
                    table
                };
                self.first(table, count.as_ref(), word, at)
            }
            Does::Top(count, by) => {
                let table = self.sorted(table, by.as_slice());
                let table = self.first(table, count.as_ref(), "top", at);
                if self.ordered {
                    table
                } else {
                    Self::without_order(table)
                }
            }
            Does::Sort(by) => {
                if !self.ordered {
                    self.s.leave_out(at, NO_ORDER);
                    return table;
                }
                self.sorted(table, by)
            }
            Does::SampleDistinct(count, column) => {
                self.sample_distinct(table, count.as_ref(), column.as_ref(), at)
            }
            Does::Render => {
                self.s.leave_out(at, "it draws the rows and changes none");
                table
            }
            Does::As(name, number) => self.named_as(at, name, *number, table),
            Does::Union(union) => self.union(union, Some(table), at),
            Does::Summarize(aggs, keys) => self.summarized(table, aggs, keys, at),
            Does::Join(join) => self.joined(table, join, at),
            Does::Expand(lists) => self.expanded_rows(table, lists, at),
            Does::Apply(lists, stages, names) => self.applied(table, lists, stages, names, at),
            Does::Parse(parse) => self.parsed(table, parse, at),
            Does::ParseKv(given) => {
                let names: Vec<String> = given.iter().map(|(n, _)| n.clone()).collect();
                let mut table = self.unlowered("parse-kv", at, table, BoxRows::Each);
                table.plan = table.plan.sets(names);
                for (name, ty) in given {
                    table.set(name, *ty);
                }
                self.never_missing(table)
            }
            Does::Search(exact, predicate) => match predicate {
                Some(predicate) => self.searched(table, predicate, *exact),
                None => table,
            },
            Does::Invoke(call) => self.invoked(table, call, at),
            Does::Unread(name, keeps) => {
                let rows = match keeps {
                    Keeps::Each => BoxRows::Each,
                    Keeps::Any => BoxRows::Any,
                };
                self.unlowered(name, at, table, rows)
            }
        }
    }

    /// `project-rename`: each new name with the old.
    fn renamed(&mut self, table: Table, pairs: &[(String, String)], at: ByteSpan) -> Table {
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut drop: Vec<String> = Vec::new();
        for (new, old) in pairs {
            // Kusto refuses a name, or a column, that is given twice.
            if set.iter().any(|(n, _)| n == new) || drop.contains(old) {
                return self.unlowered("project-rename", at, table, BoxRows::Each);
            }
            set.push((new.clone(), Term::field(old, None)));
            drop.push(old.clone());
        }
        // It refuses the name of a column that stays too, but takes that
        // of one renamed beside it: `a=b, b=a`. A column that is here
        // only because the query names it may not be in the table.
        let guessed = |name: &str| {
            table.open && name.contains('_') && super::scalar::custom(name) != Type::Unknown
        };
        let taken = set
            .iter()
            .any(|(new, _)| !drop.contains(new) && !guessed(new) && table.find(new).is_some());
        if taken {
            return self.unlowered("project-rename", at, table, BoxRows::Each);
        }
        let new_of = |old: &str| {
            let at = drop.iter().position(|n| n == old)?;
            set.get(at).map(|(new, _)| new.clone())
        };
        let mut columns: Columns = Vec::new();
        for (name, ty) in &table.columns {
            match new_of(name) {
                Some(new) => columns.push((new, *ty)),
                // One that was guessed, and that this stage makes.
                None if set.iter().any(|(new, _)| new == name) => {}
                None => columns.push((name.clone(), *ty)),
            }
        }
        let unknown = drop.iter().filter(|old| table.find(old).is_none());
        columns.extend(
            unknown
                .filter_map(|old| new_of(old))
                .map(|n| (n, Type::Unknown)),
        );
        drop.retain(|old| !set.iter().any(|(new, _)| new == old));
        let mut table = table;
        let made = table.copies.made(&set);
        let held = (table.copies).after(made, |name| !drop.iter().any(|old| old == name));
        drop.retain(|old| !held.contains(old));
        let mut table = table.with(|plan| plan.map(set).with("drop", list_of(&drop)));
        table.columns = columns;
        table
    }

    /// `distinct`, with whether it has a `*`.
    fn distinct(&mut self, table: Table, all: bool, of: &[tree::Item], at: ByteSpan) -> Table {
        let mut table = Self::unordered(table);
        if all {
            // `distinct *, a`: what the other items name, the star has already, or they
            // make a column of their own.
            if table.open || !of.is_empty() {
                return self.unlowered("distinct", at, table, BoxRows::Some);
            }
            let keys = table
                .columns
                .iter()
                .map(|(n, _)| (n.clone(), Term::field(n, None)))
                .collect();
            return table.with(|plan| {
                plan.group(Keys::by(keys, MissingKey::Same), Vec::new(), OnEmpty::None)
            });
        }
        let items = self.items(of, &mut Row::of(&table));
        let mut columns: Columns = Vec::new();
        let mut keys = Vec::new();
        for item in items {
            let name = fresh(&item.name, |n| columns.iter().any(|(c, _)| c == n));
            columns.push((name.clone(), item.ty));
            keys.push((name, item.term));
        }
        table.plan = table
            .plan
            .group(Keys::by(keys, MissingKey::Same), Vec::new(), OnEmpty::None);
        Table::new(table.plan, columns, false)
    }

    /// `sample-distinct n of column`.
    fn sample_distinct(
        &mut self,
        table: Table,
        count: Option<&Expr>,
        column: Option<&Expr>,
        at: ByteSpan,
    ) -> Table {
        let table = Self::unordered(table);
        let Some(column) = column else {
            return self.unlowered("sample-distinct", at, table, BoxRows::Any);
        };
        let mut row = Row::of(&table);
        let name = self
            .title(column, &row)
            .unwrap_or_else(|| "Column1".to_owned());
        let (term, ty) = self.term(column, &mut row);
        let keys = Keys::by(vec![(name.clone(), term)], MissingKey::Same);
        let plan = table.plan.group(keys, Vec::new(), OnEmpty::None);
        let table = Table::new(plan, vec![(name, ty)], false);
        self.first(table, count, "sample-distinct", at)
    }

    fn filtered(&mut self, table: Table, of: Option<&Expr>) -> Table {
        let Some(of) = of else { return table };
        let (table, test, gone) = self.over(table, |kql, row| kql.test(of, row));
        Self::dropped(table.with(|plan| plan.filter(test)), gone)
    }

    fn extended(&mut self, table: Table, of: &[tree::Item]) -> Table {
        let (table, items, gone) = self.over(table, |kql, row| kql.items(of, row));
        Self::given(table, items, gone)
    }

    /// The rows with what items give, and without some columns.
    fn given(mut table: Table, items: Vec<Item>, gone: Vec<String>) -> Table {
        let mut columns: Columns = Vec::new();
        let mut set: Vec<(String, Term)> = Vec::new();
        for item in items {
            // Set to itself, a column would lose a list of one.
            if reads(&item.term, &item.name) {
                table.typed(&item.name, item.ty);
                continue;
            }
            let name = fresh(&item.name, |n| set.iter().any(|(c, _)| c == n));
            columns.push((name.clone(), item.ty));
            set.push((name, item.term));
        }
        // What each is a copy of, of the row before all of them.
        let made = table.copies.made(&set);
        for (name, ty) in columns {
            table.set(&name, ty);
        }
        table.columns.retain(|(name, _)| !gone.contains(name));
        let held = (table.copies).after(made, |name| !gone.iter().any(|one| one == name));
        let gone: Vec<String> = gone.into_iter().filter(|one| !held.contains(one)).collect();
        table.with(|plan| {
            let plan = plan.map(set);
            if gone.is_empty() {
                plan
            } else {
                plan.with("drop", list_of(&gone))
            }
        })
    }

    /// `project-away` and `project-keep`, whose names may be patterns.
    fn fewer(&mut self, mut table: Table, of: &[Column], keeps: bool, at: ByteSpan) -> Table {
        let mut names: Vec<&String> = Vec::new();
        let mut patterns: Vec<&String> = Vec::new();
        for one in of {
            match one {
                Column::Named(name) => names.push(name),
                Column::Like(pattern) => patterns.push(pattern),
            }
        }
        let listed =
            |name: &str| names.iter().any(|n| *n == name) || patterns.iter().any(|p| like(p, name));
        let columns: Columns = table
            .columns
            .iter()
            .filter(|(n, _)| listed(n) == keeps)
            .cloned()
            .collect();
        if table.open && !patterns.is_empty() {
            let name = if keeps {
                "project-keep"
            } else {
                "project-away"
            };
            let mut table = self.unlowered(name, at, table, BoxRows::Each);
            table.columns = columns;
            return table;
        }
        let mut list: Vec<String> = if keeps {
            let order = table.order.iter().map(|(n, ..)| n.clone());
            let unknown = names.iter().filter(|n| table.find(n).is_none());
            let unknown = unknown.map(|n| (*n).clone());
            columns
                .iter()
                .map(|(n, _)| n.clone())
                .chain(unknown)
                .chain(order)
                .collect()
        } else {
            let known = table
                .columns
                .iter()
                .map(|(n, _)| n)
                .filter(|n| listed(n))
                .cloned();
            let unknown = names.iter().filter(|n| table.find(n).is_none());
            known.chain(unknown.map(|n| (*n).clone())).collect()
        };
        table.columns = columns;
        let held = (table.copies).after(Vec::new(), |name| {
            list.iter().any(|one| one == name) == keeps
        });
        if keeps {
            list.extend(held);
        } else {
            list.retain(|one| !held.contains(one));
        }
        if keeps {
            table.open = false;
            table.with(|plan| plan.project(Vec::new(), list))
        } else {
            table.with(|plan| plan.without(list))
        }
    }

    /// The first rows, in the order there is.
    fn first(&mut self, table: Table, n: Option<&Expr>, name: &str, at: ByteSpan) -> Table {
        let count = n.map(|n| self.term(n, &mut Row::nothing()).0);
        let n = count
            .as_ref()
            .and_then(whole_of)
            .and_then(|n| u32::try_from(n).ok());
        let Some(n) = n else {
            let text = Term::text(self.text(at));
            let args = [text]
                .into_iter()
                .chain(count)
                .map(BoxArgument::Of)
                .collect();
            let of = Boxed::new(name, Why::Unsupported, args);
            let table = Self::unordered(table);
            let plan = Plan::boxed(of, vec![table.plan], BoxRows::Some);
            return Table::new(plan, table.columns, true);
        };
        let order = table.order();
        table.with(|plan| plan.keep(Limit::stated(n), Keys::None, order))
    }

    /// Rows in an order, whose keys are columns `order::N`.
    fn sorted(&mut self, table: Table, items: &[Sort]) -> Table {
        let (mut table, set, gone) = self.over(table, |kql, row| {
            let mut set = Vec::new();
            for item in items {
                let Some(of) = &item.by else { continue };
                let (term, _) = kql.term(of, row);
                let dir = if item.up { Dir::Asc } else { Dir::Desc };
                let first = item.nulls_first.unwrap_or(item.up);
                let place = if first { Place::First } else { Place::Last };
                set.push((format!("order::{}", set.len() + 1), term, dir, place));
            }
            set
        });
        let mut gone = gone;
        gone.extend(
            table
                .order
                .iter()
                .map(|(n, ..)| n.clone())
                .filter(|n| !set.iter().any(|(m, ..)| m == n)),
        );
        table.order = set
            .iter()
            .map(|(n, _, dir, place)| (n.clone(), *dir, *place))
            .collect();
        let set = set.into_iter().map(|(n, term, ..)| (n, term)).collect();
        table.with(|plan| {
            let plan = plan.map(set);
            if gone.is_empty() {
                plan
            } else {
                plan.with("drop", list_of(&gone))
            }
        })
    }

    /// `summarize`.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    fn summarized(
        &mut self,
        table: Table,
        aggs: &[tree::Item],
        keys: &[tree::Item],
        at: ByteSpan,
    ) -> Table {
        let keyed = !keys.is_empty();
        let mut keys = self.items(keys, &mut Row::of(&table));
        let mut columns: Columns = Vec::new();
        for key in &mut keys {
            key.name = fresh(&key.name, |n| columns.iter().any(|(c, _)| c == n));
            columns.push((key.name.clone(), key.ty));
        }
        // `arg_max(t, *) by k` is the row itself; the other aggregates stand beside
        // every row of the group before that one is picked.
        let star = aggs.iter().position(|item| {
            star_call(item).is_some_and(|(call, _)| {
                matches!(call.name.as_str(), "arg_max" | "arg_min" | "take_any")
            })
        });
        if let Some(n) = star
            && keyed
            && let Some((call, names)) = star_call(&aggs[n])
        {
            let others: Vec<&tree::Item> = (aggs.iter().enumerate())
                .filter(|(i, _)| *i != n)
                .map(|(_, item)| item)
                .collect();
            // A name of a key, given to the column compared too, is refused.
            let taken = names.iter().any(|n| keys.iter().any(|k| k.name == *n));
            if taken || names.len() > 1 || (call.name == "take_any" && !names.is_empty()) {
                return self.unlowered("summarize", at, table, BoxRows::Any);
            }
            let called = names.first().copied();
            return self.picked(table, (call, called), keys, &others, at);
        }
        let mut row = Row::of(&table);
        row.aggregates = Some(Found {
            aggregates: Vec::new(),
            keyed,
            order: table.order.clone(),
        });
        let mut items: Vec<(String, Term, Type)> = Vec::new();
        let mut count = 0_usize;
        for item in aggs {
            if star_call(item).is_some() && row.open {
                return self.unlowered("summarize", at, table, BoxRows::Any);
            }
            let made = item.call().and_then(|(call, names)| {
                let several = matches!(
                    call.name.as_str(),
                    "arg_max"
                        | "arg_min"
                        | "argmax"
                        | "argmin"
                        | "percentiles"
                        | "take_any"
                        | "any"
                );
                if !several {
                    return None;
                }
                let skip: Vec<String> = keys.iter().map(|k| k.name.clone()).collect();
                let mut made = self.several(call, &skip, &mut row)?;
                for (made, name) in made.iter_mut().zip(names) {
                    name.clone_into(&mut made.0);
                }
                Some(made)
            });
            if let Some(made) = made {
                items.extend(made);
                continue;
            }
            let one = match &item.gives {
                Gives::Named(name, value) => self.assignment(name, value.as_ref(), &mut row),
                Gives::Unnamed(of) => {
                    let name = self
                        .title(of, &row)
                        .unwrap_or_else(|| unnamed(&row, &mut count));
                    let (term, ty) = self.term(of, &mut row);
                    Item {
                        name,
                        term,
                        ty,
                        plain: false,
                    }
                }
                Gives::Several(..) => self.whole_item(item.at, "Column1"),
            };
            items.push((one.name, one.term, one.ty));
        }
        let mut found = row
            .aggregates
            .take()
            .map(|f| f.aggregates)
            .unwrap_or_default();
        let mut set = Vec::new();
        let mut direct = Vec::new();
        for (name, term, ty) in items {
            let name = fresh(&name, |n| columns.iter().any(|(c, _)| c == n));
            columns.push((name.clone(), ty));
            // A value that is one aggregate has its column's name from the start.
            let hidden = under(term.draft(), "field").and_then(super::scalar::as_text);
            match hidden.and_then(|h| found.iter().position(|a| named_as(a, h))) {
                Some(n) => {
                    let agg = found.remove(n);
                    direct.push(agg.with("name", name.as_str()));
                }
                None => set.push((name, term)),
            }
        }
        // What collects values gives a list, of one value too.
        let lists = direct
            .iter()
            .filter(|agg| collects(agg))
            .filter_map(agg_name);
        let exact = set.iter().filter(|(_, term)| is_exact(term.draft()));
        let lists: Vec<String> = lists.chain(exact.map(|(name, _)| name.clone())).collect();
        let gone: Vec<String> = found.iter().filter_map(agg_name).collect();
        direct.extend(found);
        let by: Vec<(String, Term)> = keys.into_iter().map(|k| (k.name, k.term)).collect();
        let plan = table
            .plan
            .group(Keys::by(by, MissingKey::Same), direct, OnEmpty::Row);
        let plan = if set.is_empty() && gone.is_empty() {
            plan
        } else {
            let plan = plan.map(set);
            if gone.is_empty() {
                plan
            } else {
                plan.with("drop", list_of(&gone))
            }
        };
        let mut table = Table::new(plan, columns, false);
        for name in lists {
            table.copies.says(&name, true);
        }
        table
    }

    /// `summarize arg_max(t, *), … by …`: one row of each group, as it is.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    fn picked(
        &mut self,
        table: Table,
        (call, called): (&Call, Option<&str>),
        keys: Vec<Item>,
        others: &[&tree::Item],
        at: ByteSpan,
    ) -> Table {
        let name = call.name.as_str();
        let first = call.args.iter().find_map(|a| match a {
            Argument::Of(e) if name != "take_any" && !a.is_star() => Some(e),
            _ => None,
        });
        if others.iter().any(|o| star_call(o).is_some()) {
            return self.unlowered("summarize", at, table, BoxRows::Any);
        }
        let mut row = Row::of(&table);
        let by = first.map(|first| {
            let title = self.title(first, &row);
            let title = title.unwrap_or_else(|| format!("{}_", name.trim_start_matches("arg_")));
            let (term, ty) = self.term(first, &mut row);
            (title, term, ty)
        });
        // The aggregates beside it, each over its whole group.
        row.aggregates = Some(Found {
            aggregates: Vec::new(),
            keyed: true,
            order: table.order.clone(),
        });
        let items = self.items(others.iter().copied(), &mut row);
        let found = row
            .aggregates
            .take()
            .map(|f| f.aggregates)
            .unwrap_or_default();
        let gone: Vec<String> = found.iter().filter_map(agg_name).collect();
        let mut table = Self::unordered(table);
        // A key that is not a column of its own becomes one; the column whose name
        // it takes stays under another.
        let mut set = Vec::new();
        let mut per = Vec::new();
        for (n, key) in keys.iter().enumerate() {
            if key.plain {
                per.push(key.term.again());
                continue;
            }
            let hidden = format!("key::{}", n + 1);
            set.push((hidden.clone(), key.term.again()));
            per.push(Term::field(&hidden, None));
        }
        let hidden: Vec<String> = set.iter().map(|(n, _)| n.clone()).collect();
        let mut after = Vec::new();
        for (key, term) in keys.iter().zip(&per).filter(|(k, _)| !k.plain) {
            if let Some(ty) = table.find(&key.name) {
                // Not a name that a later key is about to take.
                let new = fresh(&key.name, |n| {
                    table.find(n).is_some() || keys.iter().any(|k| k.name == n)
                });
                after.push((new.clone(), Term::field(&key.name, None)));
                table.set(&new, ty);
            }
            after.push((key.name.clone(), term.again()));
            table.set(&key.name, key.ty);
        }
        let mut order = Order::default();
        // The column a name was given to is under that name alone.
        let mut replaced = None;
        if let Some((title, term, ty)) = by {
            let dir = if name == "arg_min" {
                Dir::Asc
            } else {
                Dir::Desc
            };
            let least = if name == "arg_min" {
                super::aggregate::not_empty(term.again(), ty)
            } else {
                term.again()
            };
            order.0.push((least, dir.into(), Place::Last.into()));
            let key = keys.iter().any(|k| k.name == title);
            let title = if let Some(called) = called.filter(|c| **c != *title) {
                if let Some(ty) = table.find(called) {
                    let new = fresh(called, |n| table.find(n).is_some());
                    after.push((new.clone(), Term::field(called, None)));
                    table.set(&new, ty);
                }
                if !key && reads(&term, &title) {
                    replaced = Some(title);
                }
                called.to_owned()
            } else if key {
                fresh(&title, |n| table.find(n).is_some())
            } else {
                title
            };
            if !reads(&term, &title) {
                after.push((title.clone(), term));
            }
            table.set(&title, ty);
        }
        for item in items {
            let title = fresh(&item.name, |n| table.find(n).is_some());
            table.set(&title, item.ty);
            after.push((title, item.term));
        }
        if let Some(old) = &replaced {
            table.columns.retain(|(n, _)| n != old);
            table.copies.forget(old);
        }
        let gone: Vec<String> = gone.into_iter().chain(hidden).chain(replaced).collect();
        table.with(|plan| {
            let plan = if set.is_empty() { plan } else { plan.map(set) };
            let same =
                |of: &[Term]| Keys::by(of.iter().map(Term::again).collect(), MissingKey::Same);
            let plan = if found.is_empty() {
                plan
            } else {
                plan.window(same(&per), Order::default(), Frame::All, found)
            };
            let plan = plan.keep(Limit::by(From::Engine, 1), same(&per), order);
            let plan = if after.is_empty() {
                plan
            } else {
                plan.map(after)
            };
            match (
                gone.is_empty(),
                under(plan.draft(), "node").and_then(super::scalar::as_text),
            ) {
                (true, _) => plan,
                (false, Some("map")) => plan.with("drop", list_of(&gone)),
                (false, _) => plan.without(gone),
            }
        })
    }

    /// `union`: the rows of every leg. Columns of one name and two types become
    /// two, `a_long` and `a_string`, or `a_long1` where a leg has an `a_long`.
    fn union(&mut self, of: &Union, input: Option<Table>, at: ByteSpan) -> Table {
        let tag = of.tag.clone();
        if tag.as_deref() == Some("") {
            // The column has no name, so no module says it.
            return match input {
                Some(input) => self.unlowered("union", at, input, BoxRows::Any),
                None => self.no_table("union", at),
            };
        }
        let mut legs: Vec<(String, Table)> = Vec::new();
        if let Some(input) = input {
            legs.push(("union_arg0".to_owned(), input));
        }
        for leg in &of.legs {
            let default = format!("union_arg{}", legs.len());
            let table = self.primary(&leg.of);
            legs.push((leg.called.clone().unwrap_or(default), table));
        }
        let inner = of.inner;
        let open = legs.iter().any(|(_, t)| t.open);
        let mut all: Vec<(String, Vec<Type>)> = Vec::new();
        for (_, leg) in &legs {
            self.takes_looked_up(leg.columns.len(), all.len());
            if self.is_too_much() {
                return Self::nowhere(Plan::values(Vec::new(), Vec::new()));
            }
            for (name, ty) in leg.named_before() {
                match all.iter_mut().find(|(n, _)| n == name) {
                    Some((_, types)) if types.contains(&ty) || ty == Type::Unknown => {}
                    Some((_, types)) if *types == [Type::Unknown] => *types = vec![ty],
                    Some((_, types)) => types.push(ty),
                    None => all.push((name.to_owned(), vec![ty])),
                }
            }
        }
        let before: Vec<String> = all.iter().map(|(name, _)| name.clone()).collect();
        if inner && !open {
            all.retain(|(name, types)| {
                let has = |t: &Table| t.named_before().any(|(n, _)| n == name);
                types.len() == 1 && legs.iter().all(|(_, t)| has(t))
            });
        }
        let split = by_type(&all, &before);
        for one in &split {
            // Who names `a` names the two that it becomes.
            if self.names.contains(&one.of) {
                self.names.insert(one.now.clone());
            }
        }
        let mut plans = Vec::new();
        for (name, leg) in legs {
            let leg = Self::unordered(leg);
            let (mut set, gone) = renamed_by_type(&leg, &all, &split);
            if let Some(tag) = &tag {
                set.push((tag.clone(), Term::text(&name)));
            }
            plans.push(if set.is_empty() && gone.is_empty() {
                leg.plan
            } else {
                let plan = leg.plan.map(set);
                if gone.is_empty() {
                    plan
                } else {
                    plan.with("drop", list_of(&gone))
                }
            });
        }
        let mut columns: Columns = Vec::new();
        if let Some(tag) = tag {
            columns.push((tag, Type::Str));
        }
        for (name, types) in all {
            match types.as_slice() {
                [one] => columns.push((name, *one)),
                _ => {
                    let named = split.iter().filter(|one| one.of == name);
                    columns.extend(named.map(|one| (one.now.clone(), one.ty)));
                }
            }
        }
        let alone = plans.len() == 1;
        let plan = match plans.pop() {
            Some(one) if alone => one,
            Some(last) => {
                plans.push(last);
                Plan::union(plans)
            }
            None => Plan::values(Vec::new(), Vec::new()),
        };
        let plan = if inner && !open {
            plan.project(Vec::new(), columns.iter().map(|(n, _)| n.clone()).collect())
        } else {
            plan
        };
        let mut table = Table::new(plan, columns, open);
        table.split = split.into_iter().map(|one| (one.now, one.of)).collect();
        if alone {
            table
        } else {
            self.never_missing(table)
        }
    }

    /// `join` and `lookup`.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    fn joined(&mut self, left: Table, of: &Join, at: ByteSpan) -> Table {
        let looks_up = of.looks_up;
        let kind = of.kind.as_deref().or(looks_up.then_some("leftouter"));
        let left = Self::unordered(left);
        let Some(right) = &of.right else {
            return self.unlowered("join", at, left, BoxRows::Any);
        };
        let right = self.source(right);
        let right = Self::unordered(right);
        let mut pairs: Vec<(Term, Term)> = Vec::new();
        let mut same: Vec<(String, String)> = Vec::new();
        let paired = of.on.as_ref().is_some_and(|on| {
            on.iter()
                .all(|of| self.pairs(of, &left, &right, &mut pairs, &mut same))
        });
        if !paired {
            let name = if looks_up { "lookup" } else { "join" };
            let of = Boxed::new(name, Why::Unsupported, self.whole_text(at));
            let plan = Plan::boxed(of, vec![left.plan, right.plan], BoxRows::Any);
            return Self::nowhere(plan);
        }
        let flavour = kind.unwrap_or("innerunique");
        let (join, swapped) = match flavour {
            "innerunique" | "inner" => (JoinKind::Inner, false),
            "leftouter" => (JoinKind::Left, false),
            "rightouter" => (JoinKind::Right, false),
            "fullouter" | "outer" => (JoinKind::Full, false),
            "leftsemi" => (JoinKind::Semi, false),
            "rightsemi" => (JoinKind::Semi, true),
            "leftanti" | "anti" | "leftantisemi" => (JoinKind::Anti, false),
            "rightanti" | "rightantisemi" => (JoinKind::Anti, true),
            _ => return self.unlowered("join", at, left, BoxRows::Any),
        };
        let flip = |pairs: Vec<(Term, Term)>| pairs.into_iter().map(|(a, b)| (b, a)).collect();
        if matches!(join, JoinKind::Semi | JoinKind::Anti) {
            let (of, other, pairs) = if swapped {
                (right, left, flip(pairs))
            } else {
                (left, right, pairs)
            };
            return of.with(|plan| {
                Plan::join(join, plan, other.plan, Keys::by(pairs, MissingKey::Same))
            });
        }
        let mut left = left;
        if flavour == "innerunique" {
            // Of the left rows with one key, the engine keeps one.
            let per: Vec<Term> = pairs.iter().map(|(l, _)| l.again()).collect();
            let one = if kind.is_some() {
                Limit::stated(1)
            } else {
                Limit::by(From::Default, 1)
            };
            left =
                left.with(|plan| plan.keep(one, Keys::by(per, MissingKey::Same), Order::default()));
        }
        // Each of the right's columns is looked for among the left's.
        self.takes(right.columns.len() * left.columns.len().div_ceil(64));
        if self.is_too_much() {
            return left;
        }
        let on_left = |name: &str| left.find(name).is_some() || same.iter().any(|(l, _)| l == name);
        // The right's columns, those its keys name with them.
        let mut rights = right.columns.clone();
        for (_, r) in &same {
            if !rights.iter().any(|(n, _)| n == r) {
                rights.push((r.clone(), Type::Unknown));
            }
        }
        let mut columns = left.columns.clone();
        for (l, _) in &same {
            if !columns.iter().any(|(n, _)| n == l) {
                columns.push((l.clone(), Type::Unknown));
            }
        }
        // The names in use, as a set: `n` joins of one table try `n` names for
        // each of its columns.
        let mut taken: BTreeSet<String> = columns.iter().map(|(c, _)| c.clone()).collect();
        let mut names = Vec::new();
        let mut gone = Vec::new();
        for (name, ty) in rights {
            let key = same.iter().any(|(_, r)| *r == name);
            if looks_up && key {
                if on_left(&name) {
                    if !same.iter().any(|(l, r)| *r == name && *l == name) {
                        let hidden = format!("key::{name}");
                        names.push((name, hidden.clone()));
                        gone.push(hidden);
                    }
                } else {
                    gone.push(name);
                }
                continue;
            }
            let new = if on_left(&name) {
                let new = fresh(&name, |n| taken.contains(n));
                names.push((name, new.clone()));
                new
            } else {
                name
            };
            taken.insert(new.clone());
            columns.push((new, ty));
        }
        // A column of two tables nobody knows the columns of, by the name it has
        // after a join.
        if left.open && right.open {
            for name in &self.names {
                if let Some(base) = name.strip_suffix('1')
                    && !base.is_empty()
                    && self.names.contains(base)
                    && !columns.iter().any(|(n, _)| n == name)
                    && !names.iter().any(|(old, _)| old == base)
                    && left.find(base).is_none()
                    && right.find(base).is_none()
                {
                    names.push((base.to_owned(), name.clone()));
                    columns.push((name.clone(), Type::Unknown));
                }
            }
        }
        let open = left.open || right.open;
        let inner = matches!(join, JoinKind::Inner);
        let plan = Plan::join(
            join,
            left.plan,
            right.plan,
            Keys::by(pairs, MissingKey::Same),
        );
        let plan = if names.is_empty() {
            plan
        } else {
            plan.renamed(names)
        };
        let plan = if gone.is_empty() {
            plan
        } else {
            plan.without(gone)
        };
        let table = Table::new(plan, columns, open);
        if inner {
            table
        } else {
            self.never_missing(table)
        }
    }

    /// The columns a condition of a join compares. `false` where it is none.
    fn pairs(
        &mut self,
        of: &Expr,
        left: &Table,
        right: &Table,
        out: &mut Vec<(Term, Term)>,
        same: &mut Vec<(String, String)>,
    ) -> bool {
        match &of.says {
            Says::Name(name) => {
                let name = name.text.clone();
                // A text beside a column of any type is compared as one.
                let texts = [left.find(&name), right.find(&name)].contains(&Some(Type::Str));
                let side = |kql: &mut Self, table: &Table| {
                    let term = Term::field(&name, None);
                    match table.find(&name) {
                        Some(ty) if texts && ty.is_loose() => kql.converted(term, ty, Type::Str),
                        None if texts => kql.converted(term, Type::Unknown, Type::Str),
                        _ => term,
                    }
                };
                let pair = (side(self, left), side(self, right));
                out.push(pair);
                same.push((name.clone(), name));
                true
            }
            Says::All(parts) => {
                let mut all = true;
                for part in parts {
                    all &= self.pairs(part, left, right, out, same);
                }
                all
            }
            Says::Compare(written, a, b) if written == "==" => {
                let ((Some(("left", a)), Some(("right", b)))
                | (Some(("right", b)), Some(("left", a)))) = (sided(a), sided(b))
                else {
                    return false;
                };
                let (at, bt) = (
                    left.find(a).unwrap_or(Type::Unknown),
                    right.find(b).unwrap_or(Type::Unknown),
                );
                let to = match (at.is_loose(), bt.is_loose()) {
                    (true, false) => bt,
                    (false, true) => at,
                    _ => Type::Unknown,
                };
                let l = self.converted(Term::field(a, None), at, to);
                let r = self.converted(Term::field(b, None), bt, to);
                out.push((l, r));
                same.push((a.to_owned(), b.to_owned()));
                true
            }
            _ => false,
        }
    }

    /// `invoke f(…)`.
    fn invoked(&mut self, table: Table, call: &Call, at: ByteSpan) -> Table {
        let name = call.name.as_str();
        if call.stands.function().is_some() {
            let table = Self::unordered(table);
            return self.table_function(name, at, &call.args, Some(table), &call.stands);
        }
        let enriches = name == "FileProfile";
        let mut given = Vec::new();
        for arg in &call.args {
            if let Argument::Of(value) = arg {
                let (term, _) = self.term(value, &mut Row::of(&table));
                // Its text names the column whose hashes the function reads.
                let column = (enriches && given.is_empty()).then(|| text_of(&term));
                let read = column.flatten().map(|name| Term::field(name, None));
                given.push(BoxArgument::Of(read.unwrap_or(term)));
            } else {
                given.extend(self.whole_text(arg.at()));
            }
        }
        let known = self.catalog.function(name).is_some() || enriches;
        let why = if known { Why::Closed } else { Why::Unresolved };
        let table = Self::unordered(table);
        // Its page adds columns to the rows, and a row past its limit stays with an
        // empty `ProfileAvailability`. Of the others no page says which rows they keep.
        let rows = if enriches {
            BoxRows::Each
        } else {
            BoxRows::Any
        };
        let plan = Plan::boxed(Boxed::new(name, why, given), vec![table.plan], rows);
        if !enriches {
            return self.never_missing(Table::new(plan, table.columns, true));
        }
        let sets = PROFILE.iter().map(|(n, _)| (*n).to_owned()).collect();
        let mut table = Table::new(plan.sets(sets), table.columns, true);
        for (column, ty) in PROFILE {
            table.set(column, *ty);
        }
        self.never_missing(table)
    }

    /// The tables a `search` or a `find` reads: those it names, or all.
    fn searched_tables(
        &mut self,
        names: &[(String, Name)],
        (operator, tagged): (&str, bool),
        at: ByteSpan,
    ) -> Table {
        let tag = |table: Table, name: Term| {
            if tagged {
                table.with_column(TABLE, name, Type::Str)
            } else {
                table
            }
        };
        if names.is_empty() {
            return tag(self.events("*", "*"), Term::field("$source", None));
        }
        let mut columns: Columns = Vec::new();
        let mut plans = Vec::new();
        let mut open = false;
        for (n, (name, table)) in names.iter().enumerate() {
            let own = !matches!(table.stands, Stands::Nothing);
            let of = if name.contains('*') {
                Term::field("$source", None)
            } else if own {
                Term::text(&format!("{operator}_arg{n}"))
            } else {
                Term::text(&table.text)
            };
            let table = if own {
                self.table_named(&table.text, at, &table.stands)
            } else {
                self.events(name, &table.text)
            };
            let table = tag(Self::unordered(table), of);
            self.takes_looked_up(table.columns.len(), columns.len());
            if self.is_too_much() {
                return Self::nowhere(Plan::values(Vec::new(), Vec::new()));
            }
            for (name, ty) in table.columns {
                if !columns.iter().any(|(n, _)| *n == name) {
                    columns.push((name, ty));
                }
            }
            open |= table.open;
            plans.push(table.plan);
        }
        if plans.len() == 1
            && let Some(one) = plans.pop()
        {
            return Table::new(one, columns, open);
        }
        self.never_missing(Table::new(Plan::union(plans), columns, open))
    }

    /// The rows a `search` finds: a text alone is looked for in every column.
    fn searched(&mut self, table: Table, of: &Expr, exact: bool) -> Table {
        let mut row = Row::of(&table);
        row.search = Some(exact);
        let test = self.test(of, &mut row);
        table.with(|plan| plan.filter(test))
    }

    /// `mv-expand`.
    fn expanded_rows(&mut self, table: Table, of: &Expand, at: ByteSpan) -> Table {
        if of.as_arrays {
            return self.unlowered("mv-expand", at, table, BoxRows::Any);
        }
        self.elements(table, of, "mv-expand", at).0
    }

    /// A row for each element of some columns, for the stage of this name, and the
    /// names that the elements have; or a box for the stage, and no names.
    fn elements(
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
        for (n, (item, to)) in of.lists.iter().enumerate() {
            let mut made = self.items([item], &mut Row::of(&table));
            let Some(made) = made.pop() else { continue };
            if stage == "mv-apply" && names.contains(&made.name) {
                // Two lists of one name: no page says which one the name reads.
                table.copies = copies;
                return (self.unlowered(stage, at, table, BoxRows::Any), None);
            }
            names.push(made.name.clone());
            let to = *to;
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
                let term = self.element_as(&made.name, to);
                then.push((made.name.clone(), term));
                table.set(&made.name, to);
            }
        }
        for name in &names {
            copies.forget(name);
        }
        table.copies = copies;
        let place = index
            .clone()
            .or_else(|| most.map(|_| "index::1".to_owned()));
        if let Some(index) = &index {
            table.set(index, Type::Long);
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
                    // What no list was in is one row.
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

    /// An element as the type that `to typeof(…)` names. It is no conversion: a text
    /// is no number, whatever it says.
    fn element_as(&mut self, name: &str, to: Type) -> Term {
        let element = Term::field(name, None);
        if to == Type::Str {
            return self.converted(element, Type::Dyn, to);
        }
        let row = format!("typeof::{}", to.name());
        self.made("conversion", &row, vec![(element, None)])
    }

    /// Whether what `mv-apply` does with each element depends on that element and
    /// its row alone, and can be done where the element stands beside the row: any
    /// `where` and `extend`, and one `project`.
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
        own.extend(of.index.as_deref().map(Some));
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
                    if !own.iter().copied().all(is_new) {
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
    fn applied_row_by_row(
        &mut self,
        table: Table,
        of: &Expand,
        stages: &[Stage],
        at: ByteSpan,
    ) -> Table {
        let (mut table, names) = self.elements(table, of, "mv-apply", at);
        let Some(mut own) = names else { return table };
        own.extend(of.index.clone());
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
                    self.stage(stage, table)
                }
                Does::Project(items) => {
                    let (table, items, mut gone) =
                        self.over(table, |kql, row| kql.items(items, row));
                    let gives = |name: &String| items.iter().any(|item| item.name == *name);
                    gone.extend(own.drain(..).filter(|name| !gives(name)));
                    Self::given(table, items, gone)
                }
                _ => self.stage(stage, table),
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
    fn applied(
        &mut self,
        table: Table,
        of: &Expand,
        stages: &[Stage],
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
                let term = self.element_as(name, *to);
                then.push((name.clone(), term));
                rows.set(name, *to);
            }
        }
        if let Some(index) = &index {
            rows.set(index, Type::Long);
        }
        if of.limit.is_some() {
            return self.unlowered("mv-apply", at, table, BoxRows::Any);
        }
        let rows = rows.with(|plan| {
            let plan = plan.expand(expand, DropKeep::Keep, DropKeep::Drop, Maps::Entries);
            let plan = match &index {
                Some(index) => plan.with("index", index.as_str()),
                None => plan,
            };
            if then.is_empty() {
                plan
            } else {
                plan.map(then)
            }
        });
        let made = self.stages(stages, rows);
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

    /// `parse`: one pattern over the whole text, whose groups are the columns.
    /// Where it does not match, or a value is not of its type, every column is
    /// empty.
    fn parsed(&mut self, table: Table, of: &Parse, at: ByteSpan) -> Table {
        let name = if of.only { "parse-where" } else { "parse" };
        let written = super::parse::pattern(&of.parts, of.regex, &of.flags)
            // Of two captures of one name Kusto makes two columns, which no row
            // of a module has.
            .filter(|written| {
                let names = &written.columns;
                (names.iter().enumerate()).all(|(i, (n, _))| names[..i].iter().all(|(m, _)| m != n))
            });
        let (Some(column), Some(written)) = (&of.of, written) else {
            let mut table = self.unlowered(name, at, table, BoxRows::Each);
            for part in &of.parts {
                if let Piece::Column(name, _, ty) = part {
                    table.set(name, *ty);
                }
            }
            return self.never_missing(table);
        };
        let text = self.typed(column, Type::Str, &mut Row::of(&table));
        let relaxed = of.relaxed;
        let mut values = Vec::new();
        let mut whole = vec![super::parse::matches(&written, text.again())];
        for (n, (name, ty)) in written.columns.iter().enumerate() {
            let group = i64::try_from(n + 1).unwrap_or(i64::MAX);
            let of = super::parse::group(&written, group, text.again());
            let value = if *ty == Type::Str {
                of
            } else {
                let of = Term::call("trim", vec![of]);
                self.converted(of, Type::Str, *ty)
            };
            if *ty != Type::Str && !relaxed {
                whole.push(Predicate::present(value.again()));
            }
            values.push((name.clone(), value, *ty));
        }
        let mut table = table;
        // One test for all of them, worked out once.
        let fits = if whole.len() == 1 {
            whole.remove(0)
        } else {
            Predicate::all(whole)
        };
        let hidden = "parse::fits";
        let mut set = Vec::new();
        for (name, value, ty) in values {
            let other = (ty == Type::Str).then(|| Term::text(""));
            let when = Predicate::truth(Term::field(hidden, None));
            set.push((name.clone(), Term::choose(vec![(when, value)], other)));
            table.set(&name, ty);
        }
        let only = of.only;
        table.with(|plan| {
            let plan = plan.map(vec![(hidden.to_owned(), Term::bool(fits))]);
            let plan = if only {
                plan.filter(Predicate::truth(Term::field(hidden, None)))
            } else {
                plan
            };
            plan.map(set).with("drop", list_of(&[hidden.to_owned()]))
        })
    }
}

/// A text column, `""` where a row has none.
fn text_or_empty(column: &str) -> Term {
    Term::call("coalesce", vec![Term::field(column, None), Term::text("")])
}

fn list_of(names: &[String]) -> crate::form::Json {
    crate::form::list(names.iter().map(|n| crate::form::text(n)).collect())
}

/// The column of the row that a term is, if it is one.
pub(super) fn field_of(term: &Term) -> Option<&str> {
    let of = term.draft();
    under(of, "field")
        .filter(|_| under(of, "of").is_none())
        .and_then(super::scalar::as_text)
}

/// Whether a term is a column of the row, by this name.
pub(super) fn reads(term: &Term, name: &str) -> bool {
    field_of(term) == Some(name)
}

fn agg_name(of: &Aggregate) -> Option<String> {
    under(of.draft(), "name")
        .and_then(super::scalar::as_text)
        .map(str::to_owned)
}

/// Whether an aggregate gives the values it reads, as a list.
fn collects(of: &Aggregate) -> bool {
    let what = under(of.draft(), "agg").and_then(super::scalar::as_text);
    matches!(what, Some("list" | "set"))
}

fn named_as(of: &Aggregate, name: &str) -> bool {
    under(of.draft(), "name").and_then(super::scalar::as_text) == Some(name)
}

/// Whether a condition asks something of every column: `* has "a"`. A `*` stands
/// at the left of an operator that compares, and nowhere else.
fn reads_all(of: &Expr) -> bool {
    let mut left = vec![of];
    while let Some(of) = left.pop() {
        match &of.says {
            Says::Star => return true,
            Says::All(each) | Says::Any(each) => left.extend(each),
            Says::Compare(_, a, b) => left.extend([&**a, &**b]),
            Says::Not(call) | Says::Call(call) => {
                left.extend(call.args.iter().filter_map(|of| match of {
                    Argument::Of(of) => Some(of),
                    _ => None,
                }));
            }
            _ => {}
        }
    }
    false
}

/// The call of an item that has a `*`, with the names it is under.
fn star_call(of: &tree::Item) -> Option<(&Call, Vec<&str>)> {
    of.call()
        .filter(|(call, _)| call.args.iter().any(Argument::is_star))
}

/// The next name Kusto gives a column without one: the first the table lacks.
fn unnamed(row: &Row<'_>, count: &mut usize) -> String {
    loop {
        *count += 1;
        let name = format!("Column{count}");
        if row.find(&name).is_none() {
            return name;
        }
    }
}

/// `$left.a`: its side and its name.
fn sided(of: &Expr) -> Option<(&'static str, &str)> {
    match &of.says {
        Says::Side(true, name) => Some(("left", name)),
        Says::Side(false, name) => Some(("right", name)),
        _ => None,
    }
}

/// Whether a name is of a pattern, whose `*` is any text.
fn like(pattern: &str, name: &str) -> bool {
    let mut parts = pattern.split('*');
    let Some(mut rest) = parts.next().and_then(|first| name.strip_prefix(first)) else {
        return false;
    };
    let mut parts: Vec<&str> = parts.collect();
    let Some(last) = parts.pop() else {
        return rest.is_empty();
    };
    for part in parts {
        match rest.split_once(part) {
            Some((_, after)) => rest = after,
            None => return false,
        }
    }
    rest.ends_with(last)
}

//! Tables: a pipeline as a plan, stage by stage.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use std::rc::Rc;

use opentide_core::ByteSpan;
use opentide_kql::ast::{
    Argument, AsOperator, ColumnItem, ColumnRef, DatatableExpression, Expr, FunctionCall, LetValue,
    OperatorOption, QualifiedTable, SortItem, TabularExpression, TabularOperator, TabularPrimary,
    TabularSource, UnionLeg, UnionOperator,
};
use opentide_kql::{Dialect, SyntaxNode, SyntaxToken, catalog};
use opentide_parse::ast::AstNode as _;

use super::aggregate::Found;
use super::scalar::{Row, custom, text_of, whole_of};
use super::types::{Columns, Table, Type, order_of};
use super::{Bound, Env, Kql, Made, Scope, name_of, span};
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

/// The value of an option, as text.
pub(super) fn option(options: impl Iterator<Item = OperatorOption>, name: &str) -> Option<String> {
    let mut options = options.filter(|o| o.name().is_some_and(|t| t.text() == name));
    let value = options.next()?.value()?;
    let value = value.value()?;
    Some(name_of(&value))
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

/// The column of a `search` that says which table a row is of.
const TABLE: &str = "$table";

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
    pub(super) fn tabular(&mut self, of: &TabularExpression, env: &Scope) -> Table {
        let table = match of.tabular_source() {
            Some(source) => self.source(&source, env),
            None => self.no_table("a table", of.syntax()),
        };
        self.stages(of.tabular_operators(), table, env)
    }

    /// The stages after a table.
    pub(super) fn stages(
        &mut self,
        of: impl Iterator<Item = TabularOperator>,
        mut table: Table,
        env: &Scope,
    ) -> Table {
        let mut env = Rc::clone(env);
        for stage in of {
            let at = self.s.place(span(stage.syntax()));
            if let TabularOperator::AsOperator(of) = &stage {
                (table, env) = self.named_as(of, table, &env);
                continue;
            }
            table = self.stage(&stage, table, &env);
            table.plan = table.plan.at(at, self.s.via());
            table.plan = self.s.eased(table.plan);
        }
        table
    }

    /// `as X`: the rows so far, which the stages after it read as `X`.
    fn named_as(&mut self, of: &AsOperator, table: Table, env: &Scope) -> (Table, Scope) {
        self.s
            .leave_out(span(of.syntax()), "it names the rows and changes none");
        let Some(name) = of.name().map(|t| name_of(&t)) else {
            return (table, Rc::clone(env));
        };
        if self.source.matches(name.as_str()).count() < 2 {
            return (table, Rc::clone(env));
        }
        let plan_name = format!("as::{name}::{}", self.number());
        let plan = self.s.plan(&plan_name, table.plan, true);
        let rows = Self::unordered(Table {
            plan: plan.again(),
            columns: table.columns.clone(),
            open: table.open,
            order: table.order.clone(),
        });
        let bound = Bound::Plan(rows.plan, rows.columns, rows.open);
        self.bound.insert(name.clone());
        (Table { plan, ..table }, Env::with(&name, bound, env))
    }

    /// A table nobody can make of the query's text.
    fn no_table(&mut self, name: &str, node: &SyntaxNode) -> Table {
        let of = Boxed::new(name, Why::Unsupported, self.whole_text(node));
        let plan =
            Plan::boxed(of, Vec::new(), BoxRows::Any).at(self.s.place(span(node)), self.s.via());
        Self::nowhere(plan)
    }

    fn source(&mut self, of: &TabularSource, env: &Scope) -> Table {
        if self.level >= super::MOST_LEVELS {
            return self.no_table("a table this deep", of.syntax());
        }
        self.level += 1;
        let table = self.primary_of(of, env);
        self.level -= 1;
        table
    }

    fn primary_of(&mut self, of: &TabularSource, env: &Scope) -> Table {
        match of.tabular_primary() {
            Some(primary) => self.primary(&primary, env),
            None => self.no_table("a table", of.syntax()),
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    fn primary(&mut self, of: &TabularPrimary, env: &Scope) -> Table {
        let at = span(of.syntax());
        let place = self.s.place(at);
        let mut table = match of {
            TabularPrimary::TableRef(of) => match of.table() {
                Some(name) => self.table_named(&name_of(&name), at, env),
                None => self.no_table("a table", of.syntax()),
            },
            TabularPrimary::QualifiedTable(of) => self.qualified(of, env),
            TabularPrimary::ParenTabular(of) => match of.tabular_expression() {
                Some(inner) => self.tabular(&inner, env),
                None => self.no_table("()", of.syntax()),
            },
            TabularPrimary::PrintOperator(of) if nameless(of.syntax()) => {
                self.no_table("print", of.syntax())
            }
            TabularPrimary::PrintOperator(of) => {
                let one = Table::new(super::scalar::one_row(), Vec::new(), false);
                if several_columns(of.column_items()) {
                    return self.unlowered("print", of.syntax(), one, BoxRows::Any);
                }
                let mut items = Vec::new();
                for (n, item) in of.column_items().enumerate() {
                    let mut row = Row::nothing();
                    let default = format!("print_{n}");
                    items.push(match &item {
                        ColumnItem::Assignment(of) => self.assignment(
                            of.name().and_then(|n| n.name()),
                            of.value(),
                            env,
                            &mut row,
                        ),
                        ColumnItem::Expr(of) => {
                            let (term, ty) = self.term(of, env, &mut row);
                            Item {
                                name: default,
                                term,
                                ty,
                                plain: false,
                            }
                        }
                        ColumnItem::TupleAssignment(_) => self.whole_item(&item, &default),
                    });
                }
                Self::projected(one, items)
            }
            TabularPrimary::UnionOperator(of) => self.union(of, None, env),
            TabularPrimary::DatatableExpression(of) => self.written(of, env),
            TabularPrimary::ExternaldataExpression(of) => {
                let columns: Columns = of
                    .datatable_columns()
                    .filter_map(|c| Some((name_of(&c.name()?), self.type_of(c.r#type().as_ref()))))
                    .collect();
                let mut files = of.exprs();
                let name = match (files.next(), files.next()) {
                    (None, _) => Some("externaldata".to_owned()),
                    (Some(file), None) => {
                        let (term, _) = self.term(&file, env, &mut Row::nothing());
                        text_of(&term).filter(|n| !n.is_empty()).map(str::to_owned)
                    }
                    (Some(_), Some(_)) => None,
                };
                let Some(name) = name else {
                    // A reference has the name of one file.
                    return self.no_table("externaldata", of.syntax());
                };
                let names = columns.iter().map(|(n, _)| n.clone()).collect();
                self.never_missing(Table::new(Plan::reference(&name, names), columns, false))
            }
            TabularPrimary::RangeOperator(of) => {
                let name = of.column().map(|t| name_of(&t)).unwrap_or_default();
                match (of.from(), of.to(), of.step()) {
                    (Some(from), Some(to), Some(step)) => {
                        self.points(&name, [&from, &to, &step], env, of.syntax())
                    }
                    _ => self.no_table("range", of.syntax()),
                }
            }
            TabularPrimary::FunctionCall(of) => self.table_call(of, env),
            TabularPrimary::MaterializeExpression(of) => match of.body() {
                Some(body) => {
                    let mut table = self.tabular(&body, env);
                    let name = format!("materialize::{}", self.number());
                    table.plan = self.s.plan(&name, table.plan, true);
                    table
                }
                None => self.no_table("materialize", of.syntax()),
            },
            TabularPrimary::SearchSource(of) => {
                let mut names: Vec<(String, String)> = of
                    .table()
                    .iter()
                    .map(|t| (name_of(t), name_of(t)))
                    .collect();
                for of in of.table_patterns() {
                    let name = self.text(of.syntax()).to_owned();
                    names.push((name.clone(), name));
                }
                for of in of.qualified_tables() {
                    let name = self.text(of.syntax()).to_owned();
                    let last = of
                        .table_ref()
                        .and_then(|t| t.table())
                        .map_or_else(|| name.clone(), |t| name_of(&t));
                    names.push((name, last));
                }
                // `find` says which table a row is of in a column, `search` in `$table`.
                let finds = of.find_project().is_some()
                    || self.text(of.syntax()).trim_start().starts_with("find");
                let tagged = finds || self.source.contains(TABLE);
                let table = self.searched_tables(
                    &names,
                    (if finds { "find" } else { "search" }, tagged),
                    at,
                    env,
                );
                let exact =
                    option(of.operator_options(), "kind").as_deref() == Some("case_sensitive");
                let found = match of.predicate() {
                    Some(predicate) => self.searched(table, &predicate, exact, env),
                    None => table,
                };
                let columns = of.find_project().map(|p| {
                    let columns = p.find_columns();
                    columns
                        .filter_map(|c| {
                            Some((name_of(&c.name()?), self.type_of(c.r#type().as_ref())))
                        })
                        .collect::<Vec<_>>()
                });
                let found = if finds {
                    let tag = option(of.operator_options(), "withsource")
                        .unwrap_or_else(|| "source_".to_owned());
                    found.with_column(&tag, Term::field(TABLE, None), Type::Str)
                } else {
                    found
                };
                let columns = columns.map(|mut columns| {
                    if finds && !columns.is_empty() {
                        let tag = option(of.operator_options(), "withsource")
                            .unwrap_or_else(|| "source_".to_owned());
                        columns.insert(0, (tag, Type::Str));
                    }
                    columns
                });
                match columns {
                    Some(columns) if !columns.is_empty() => {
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
                    _ => found,
                }
            }
            TabularPrimary::ScalarSource(of) => match of.expr() {
                Some(value) => match self.table_of(&value, env) {
                    Some(table) => table,
                    None => {
                        let (term, ty) = self.term(&value, env, &mut Row::nothing());
                        let one = Table::new(super::scalar::one_row(), Vec::new(), false);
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
                },
                None => self.no_table("a value", of.syntax()),
            },
        };
        table.plan = table.plan.at(place, self.s.via());
        table
    }

    /// The type a declaration writes.
    fn type_of(&self, of: Option<&opentide_kql::ast::Type>) -> Type {
        of.and_then(opentide_kql::ast::Type::name)
            .map_or(Type::Unknown, |t| Type::named(t.text()))
    }

    /// An expression as a table, where it is one.
    pub(super) fn table_of(&mut self, of: &Expr, env: &Scope) -> Option<Table> {
        match super::bare(of) {
            Expr::NameRef(name) => {
                let at = span(name.syntax());
                let name = name_of(&name.name()?);
                match env.find(&name) {
                    Some(Bound::Value(..)) => None,
                    Some(Bound::Scalar(..)) if !self.is_table(&name, env) => None,
                    _ => Some(self.table_named(&name, at, env)),
                }
            }
            Expr::FunctionCall(call) if self.gives_table(&call, env) => {
                Some(self.table_call(&call, env))
            }
            _ => None,
        }
    }

    /// Whether a name stands for a table.
    pub(super) fn is_table(&self, name: &str, env: &Scope) -> bool {
        match env.find(name) {
            Some(Bound::Tabular(..) | Bound::Plan(..)) => true,
            Some(Bound::Scalar(value, scope, _)) => match super::bare(value) {
                Expr::NameRef(inner) => inner
                    .name()
                    .is_some_and(|t| name_of(&t) != name && self.is_table(&name_of(&t), scope)),
                Expr::FunctionCall(call) => self.gives_table(&call, scope),
                _ => false,
            },
            Some(Bound::Function(of, ..)) => {
                matches!(of.body(), Some(LetValue::TabularExpression(_)))
            }
            Some(Bound::Value(..)) => false,
            Some(Bound::Root) | None => self.catalog.table(name).is_some() || name.ends_with("_CL"),
        }
    }

    fn gives_table(&self, call: &FunctionCall, env: &Scope) -> bool {
        let Some(name) = call.name().map(|t| name_of(&t)) else {
            return false;
        };
        match env.find(&name) {
            Some(Bound::Function(of, scope, ..)) => match of.body() {
                Some(LetValue::TabularExpression(_)) => true,
                Some(LetValue::Expr(Expr::NameRef(inner))) => inner
                    .name()
                    .is_some_and(|t| self.is_table(&name_of(&t), scope)),
                _ => false,
            },
            _ => {
                matches!(
                    name.as_str(),
                    "table" | "_GetWatchlist" | "materialize" | "external_table"
                ) || self.catalog.asim_parser(&name).is_some()
            }
        }
    }

    /// Whether a call may give a table: not one of Kusto's own functions of
    /// values, nor one the query defines as a value.
    pub(super) fn may_be_table(&self, call: &FunctionCall, env: &Scope) -> bool {
        let Some(name) = call.name().map(|t| name_of(&t)) else {
            return true;
        };
        match env.find(&name) {
            Some(Bound::Function(..)) => self.gives_table(call, env),
            _ => self.gives_table(call, env) || self.catalog.function(&name).is_none(),
        }
    }

    /// The table a name stands for: a `let`, or a table of the workspace.
    pub(super) fn table_named(&mut self, name: &str, at: ByteSpan, env: &Scope) -> Table {
        match env.find(name) {
            Some(Bound::Plan(plan, columns, open)) => {
                Table::new(plan.again(), columns.clone(), *open)
            }
            Some(Bound::Tabular(value, scope, place, depth, made)) => {
                self.uses(*place);
                if let Some(made) = made.get() {
                    let mut table =
                        Table::new(Plan::named(&made.plan), made.columns.clone(), made.open);
                    table.order.clone_from(&made.order);
                    return table;
                }
                if !self.may_expand() {
                    return self.too_many(name, at, Vec::new());
                }
                // What it stands for is in no expansion but those its `let` is in.
                let kept = self.s.step_out(*depth);
                let mut table = self.tabular(value, scope);
                self.s.step_in(kept);
                let mut plan = format!("let::{name}");
                if self.s.has_plan(&plan) {
                    plan = format!("let::{name}::{}", self.number());
                }
                table.plan = self.s.plan(&plan, table.plan, false);
                let _ = made.set(Made {
                    plan,
                    columns: table.columns.clone(),
                    open: table.open,
                    order: table.order.clone(),
                });
                table
            }
            Some(Bound::Scalar(value, scope, place)) => {
                self.uses(*place);
                let (value, scope) = (value.clone(), scope.clone());
                if !self.may_expand() {
                    return self.too_many(name, at, Vec::new());
                }
                self.enter(&format!("let::{name}"), at);
                let table = match self.table_of(&value, &scope) {
                    Some(table) => table,
                    None => self.no_table(name, value.syntax()),
                };
                self.s.leave();
                table
            }
            Some(Bound::Function(..)) => self.table_function(name, at, &[], None, env),
            Some(Bound::Value(term, _)) => {
                let of = Boxed::new(name, Why::Unsupported, vec![BoxArgument::Of(term.again())]);
                Self::nowhere(Plan::boxed(of, Vec::new(), BoxRows::Any))
            }
            Some(Bound::Root) | None => {
                if self.catalog.asim_parser(name).is_some() {
                    return self.parser(name, Vec::new());
                }
                self.events(name, name)
            }
        }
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
        let has = |columns: &Columns, name: &str| columns.iter().any(|(n, _)| n == name);
        for (own, of, ty) in [(clock, "$time", Type::Time), ("Type", "$source", Type::Str)] {
            if self.names.contains(own) && (open || has(&columns, own)) {
                set.push((own.to_owned(), Term::field(of, None)));
                if !has(&columns, own) {
                    columns.push((own.to_owned(), ty));
                }
            }
        }
        if open {
            for name in &self.names {
                let ty = custom(name);
                if ty != Type::Unknown && !has(&columns, name) && name.contains('_') {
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
        Table::new(plan, columns, open)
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
        self.never_missing(Table::new(plan, columns, true))
    }

    /// A call that gives a table.
    /// `workspace("w").T`: a table of another place, by the whole name.
    fn qualified(&mut self, of: &QualifiedTable, env: &Scope) -> Table {
        let mut parts = of.syntax().descendants().filter_map(Expr::cast);
        if parts.any(|part| super::outline::connective(&part).is_some()) {
            // A place that a condition names is no name.
            return self.no_table("a table", of.syntax());
        }
        let name = self.text(of.syntax()).to_owned();
        if let Some(last) = of.table_ref().and_then(|t| t.table()) {
            return self.events(&name, &name_of(&last));
        }
        if let Some(pattern) = of.table_pattern() {
            let last = self.text(pattern.syntax()).to_owned();
            return self.events(&name, &last);
        }
        let mut calls: Vec<FunctionCall> = of.function_calls().collect();
        match (calls.pop(), calls.is_empty()) {
            (Some(call), true) => self.table_call(&call, env),
            // `workspace("w").f(…)` is a function of that place, and not the one
            // of this name here.
            (Some(call), false) => {
                let name = call.name().map_or_else(String::new, |t| name_of(&t));
                let name = if name.is_empty() { "a call" } else { &name };
                self.no_table(name, of.syntax())
            }
            (None, _) => self.no_table("a table", of.syntax()),
        }
    }

    fn table_call(&mut self, of: &FunctionCall, env: &Scope) -> Table {
        let at = span(of.syntax());
        let Some(name) = of.name().map(|t| name_of(&t)) else {
            return self.no_table("a call", of.syntax());
        };
        let args: Vec<Argument> = of.arguments().collect();
        if let Some(Bound::Function(..)) = env.find(&name) {
            return self.table_function(&name, at, &args, None, env);
        }
        let mut given = Vec::new();
        for arg in &args {
            match arg {
                Argument::NamedArgument(n) => {
                    if let (Some(name), Some(value)) = (n.name(), n.value()) {
                        let (term, _) = self.term(&value, env, &mut Row::nothing());
                        given.push(BoxArgument::Named(name_of(&name), term));
                    }
                }
                Argument::Expr(value) => {
                    let (term, _) = self.term(value, env, &mut Row::nothing());
                    given.push(BoxArgument::Of(term));
                }
                other => {
                    given.extend(self.whole_text(other.syntax()));
                }
            }
        }
        let first = match given.first() {
            Some(BoxArgument::Of(term)) => text_of(term).map(str::to_owned),
            _ => None,
        };
        match (name.as_str(), first) {
            ("table", Some(table)) => self.table_named(&table, at, env),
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
            }
            _ if self.catalog.asim_parser(&name).is_some() => self.parser(&name, given),
            _ => {
                let why = if self.catalog.function(&name).is_some() {
                    Why::Unsupported
                } else {
                    self.s.used(format!("function::{name}"));
                    Why::Unresolved
                };
                let plan = Plan::boxed(Boxed::new(&name, why, given), Vec::new(), BoxRows::Any)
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
        env: &Scope,
    ) -> Table {
        let before: Vec<Plan> = piped.iter().map(|t| t.plan.again()).collect();
        let Some((definition, scope)) = self.entered(name, args, piped, env, &Row::nothing())
        else {
            return self.too_many(name, at, before);
        };
        if !self.may_expand() {
            return self.too_many(name, at, before);
        }
        self.enter(name, at);
        let table = match definition.body() {
            Some(LetValue::TabularExpression(body)) => self.tabular(&body, &scope),
            Some(LetValue::Expr(body)) => match self.table_of(&body, &scope) {
                Some(table) => table,
                None => self.too_many(name, at, before),
            },
            _ => self.too_many(name, at, before),
        };
        self.s.leave();
        table
    }

    /// `datatable (…) […]`.
    pub(super) fn written(&mut self, of: &DatatableExpression, env: &Scope) -> Table {
        let columns: Columns = of
            .datatable_columns()
            .filter_map(|c| Some((name_of(&c.name()?), self.type_of(c.r#type().as_ref()))))
            .collect();
        // Kusto refuses a column that is declared twice, and one without a name.
        if columns.iter().any(|(n, _)| n.is_empty())
            || (columns.iter().enumerate())
                .any(|(i, (n, _))| columns[..i].iter().any(|(c, _)| c == n))
        {
            return self.no_table("datatable", of.syntax());
        }
        let values: Vec<Expr> = of.exprs().collect();
        // Rows are full ones, or Kusto refuses the table.
        if !values.len().is_multiple_of(columns.len().max(1)) {
            return self.no_table("datatable", of.syntax());
        }
        let rows = values
            .chunks(columns.len().max(1))
            .map(|row| {
                row.iter()
                    .zip(&columns)
                    .map(|(value, (_, ty))| {
                        let (term, from) = self.term(value, env, &mut Row::nothing());
                        self.converted(term, from, *ty)
                    })
                    .collect()
            })
            .collect();
        let names = columns.iter().map(|(n, _)| n.clone()).collect();
        Table::new(Plan::values(names, rows), columns, false)
    }

    /// `range x from a to b step c`, its points written out where they are few.
    fn points(&mut self, name: &str, of: [&Expr; 3], env: &Scope, node: &SyntaxNode) -> Table {
        let mut row = Row::nothing();
        let [from, to, step] = of.map(|e| self.term(e, env, &mut row));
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
        .at(self.s.place(span(node)), self.s.via());
        Table::new(plan, vec![(name.to_owned(), ty)], false)
    }

    /// The columns items give, each value reading the row before all of them.
    fn items(
        &mut self,
        of: impl Iterator<Item = ColumnItem>,
        env: &Scope,
        row: &mut Row<'_>,
    ) -> Vec<Item> {
        let mut out: Vec<Item> = Vec::new();
        let mut count = 0_usize;
        for item in of {
            match &item {
                ColumnItem::Assignment(of) => {
                    out.push(self.assignment(
                        of.name().and_then(|n| n.name()),
                        of.value(),
                        env,
                        row,
                    ));
                }
                ColumnItem::Expr(of) => {
                    let name = self.title(of, row);
                    let name = name.unwrap_or_else(|| unnamed(row, &mut count));
                    let (term, ty) = self.term(of, env, row);
                    // `tostring(a)` of a string is the column itself.
                    let plain = reads(&term, &name)
                        && (matches!(super::bare(of), Expr::NameRef(_))
                            || row.find(&name) == Some(ty));
                    out.push(Item {
                        name,
                        term,
                        ty,
                        plain,
                    });
                }
                ColumnItem::TupleAssignment(_) => {
                    let name = unnamed(row, &mut count);
                    let made = self.whole_item(&item, &name);
                    out.push(made);
                }
            }
        }
        out
    }

    fn assignment(
        &mut self,
        name: Option<SyntaxToken>,
        value: Option<Expr>,
        env: &Scope,
        row: &mut Row<'_>,
    ) -> Item {
        let name = name.map(|t| name_of(&t)).unwrap_or_default();
        let (term, ty) = match value {
            Some(value) => self.term(&value, env, row),
            None => (Term::constant(Constant::Missing), Type::Unknown),
        };
        Item {
            name,
            term,
            ty,
            plain: false,
        }
    }

    /// An item nobody lowers, as a box.
    fn whole_item(&mut self, of: &ColumnItem, name: &str) -> Item {
        let mut whole = self.whole_text(of.syntax());
        whole.push(BoxArgument::Row);
        let boxed = Boxed::new("(a, b) =", Why::Unsupported, whole);
        let term = Term::boxed(boxed).at(self.s.place(span(of.syntax())), self.s.via());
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
        use opentide_kql::ColumnName;
        match super::bare(of) {
            Expr::NameRef(of) => Some(name_of(&of.name()?)),
            Expr::MemberExpr(of) => {
                let object = self.title(&of.object()?, row)?;
                Some(format!("{object}_{}", name_of(&of.member()?)))
            }
            Expr::IndexExpr(of) => {
                let object = self.title(&of.object()?, row)?;
                let key = of.index()?;
                let key = match &key {
                    Expr::Literal(key) => name_of(&key.value()?),
                    _ => return None,
                };
                Some(format!("{object}_{key}"))
            }
            Expr::FunctionCall(of) => {
                let name = name_of(&of.name()?);
                if row.aggregates.is_some() && self.s.profile.row("aggregate", &name).is_some() {
                    let mut args = of.arguments();
                    let first = args.next().and_then(|a| match a {
                        Argument::Expr(first) => self.title(&first, row),
                        _ => None,
                    });
                    if name == "percentile" {
                        let Some(Argument::Expr(at)) = args.next() else {
                            return None;
                        };
                        let at = self.text(at.syntax()).replace('.', "_");
                        return Some(format!("percentile_{}_{at}", first.unwrap_or_default()));
                    }
                    return super::aggregate::aggregate_title(&name, first);
                }
                let known = self.catalog.function(&name)?;
                let mut args = of.arguments();
                let first = match args.next() {
                    Some(Argument::Expr(first)) => Some(first),
                    _ => None,
                };
                let alone = args.next().is_none();
                let argument = || first.as_ref().and_then(|a| self.title(a, row));
                let prefix = known.column_prefix.as_deref().unwrap_or(&name);
                match known.column? {
                    ColumnName::Argument => argument(),
                    ColumnName::OnlyArgument if alone => argument(),
                    ColumnName::OnlyArgument => None,
                    ColumnName::NameAndArgument | ColumnName::PrefixAndArgument => {
                        Some(format!("{prefix}_{}", argument().unwrap_or_default()))
                    }
                    ColumnName::Prefix => Some(prefix.to_owned()),
                    ColumnName::ArgumentValue => match first? {
                        Expr::Literal(of) => Some(super::literal::strings(&of)),
                        _ => None,
                    },
                }
            }
            _ => None,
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
            if item.plain && name == item.name {
                keep.push(name);
            } else {
                set.push((name, item.term));
            }
        }
        let order = table.order;
        let mut out = Table::new(table.plan.project(set, keep), columns, false);
        out.order = order;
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

    /// Without the columns that hold the order.
    pub(super) fn unordered(mut table: Table) -> Table {
        let order = std::mem::take(&mut table.order);
        Self::dropped(table, order.into_iter().map(|(n, ..)| n).collect())
    }

    /// A stage of which only its name is known: a box over the rows before.
    fn unlowered(&mut self, name: &str, node: &SyntaxNode, table: Table, rows: BoxRows) -> Table {
        let of = Boxed::new(name, Why::Unsupported, self.whole_text(node));
        let columns = match rows {
            BoxRows::Each | BoxRows::Some => table.columns.clone(),
            BoxRows::Any => Vec::new(),
        };
        let table = Self::unordered(table);
        let at = self.s.place(span(node));
        let plan = Plan::boxed(of, vec![table.plan], rows).at(at, self.s.via());
        Table::new(plan, columns, true)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    fn stage(&mut self, of: &TabularOperator, table: Table, env: &Scope) -> Table {
        let node = of.syntax();
        if nameless(node) {
            let called = node.first_token().map(|t| t.text().to_owned());
            let called = called.unwrap_or_default();
            return self.unlowered(&called, node, table, BoxRows::Any);
        }
        match of {
            TabularOperator::WhereOperator(of) => self.filtered(table, of.predicate(), env),
            TabularOperator::FilterOperator(of) => self.filtered(table, of.predicate(), env),
            TabularOperator::ExtendOperator(of) if several_columns(of.column_items()) => {
                self.unlowered("extend", node, table, BoxRows::Each)
            }
            TabularOperator::SerializeOperator(of) if several_columns(of.column_items()) => {
                self.unlowered("serialize", node, table, BoxRows::Each)
            }
            TabularOperator::ProjectOperator(of) if several_columns(of.column_items()) => {
                self.unlowered("project", node, table, BoxRows::Any)
            }
            TabularOperator::DistinctOperator(of) if several_columns(of.column_items()) => {
                self.unlowered("distinct", node, table, BoxRows::Any)
            }
            TabularOperator::SummarizeOperator(of) if several_columns(of.column_items()) => {
                self.unlowered("summarize", node, table, BoxRows::Any)
            }
            TabularOperator::ExtendOperator(of) => self.extended(table, of.column_items(), env),
            TabularOperator::SerializeOperator(of) => {
                let mut items = of.column_items().peekable();
                if items.peek().is_none() {
                    self.s.leave_out(span(node), "it changes no row");
                    return table;
                }
                self.extended(table, items, env)
            }
            TabularOperator::ProjectOperator(of) => {
                let (table, items, _) =
                    self.over(table, |kql, row| kql.items(of.column_items(), env, row));
                Self::projected(table, items)
            }
            TabularOperator::ProjectAwayOperator(of) => {
                self.fewer(table, of.column_refs(), false, node)
            }
            TabularOperator::ProjectKeepOperator(of) => {
                self.fewer(table, of.column_refs(), true, node)
            }
            TabularOperator::ProjectReorderOperator(_) => {
                self.s
                    .leave_out(span(node), "the order of the columns changes no alert");
                table
            }
            TabularOperator::ProjectRenameOperator(of) => {
                let mut set: Vec<(String, Term)> = Vec::new();
                let mut drop: Vec<String> = Vec::new();
                for item in of.rename_items() {
                    let (Some(ColumnRef::NameRef(new)), Some(ColumnRef::NameRef(old))) =
                        (item.new(), item.old())
                    else {
                        return self.unlowered("project-rename", node, table, BoxRows::Each);
                    };
                    let (Some(new), Some(old)) = (new.name(), old.name()) else {
                        continue;
                    };
                    let (new, old) = (name_of(&new), name_of(&old));
                    // Kusto refuses a name, or a column, that is given twice.
                    if set.iter().any(|(n, _)| *n == new) || drop.contains(&old) {
                        return self.unlowered("project-rename", node, table, BoxRows::Each);
                    }
                    set.push((new, Term::field(&old, None)));
                    drop.push(old);
                }
                // It refuses the name of a column that stays too, but takes that
                // of one renamed beside it: `a=b, b=a`. A column that is here
                // only because the query names it may not be in the table.
                let guessed = |name: &str| {
                    table.open && name.contains('_') && super::scalar::custom(name) != Type::Unknown
                };
                let taken = set.iter().any(|(new, _)| {
                    !drop.contains(new) && !guessed(new) && table.find(new).is_some()
                });
                if taken {
                    return self.unlowered("project-rename", node, table, BoxRows::Each);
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
                let mut table = table.with(|plan| plan.map(set).with("drop", list_of(&drop)));
                table.columns = columns;
                table
            }
            TabularOperator::CountOperator(of) => {
                let table = Self::unordered(table);
                let name = of
                    .name()
                    .map_or_else(|| "Count".to_owned(), |t| t.text().to_owned());
                let plan = table.plan.group(
                    Keys::None,
                    vec![Aggregate::new(&name, Agg::Rows)],
                    OnEmpty::Row,
                );
                Table::new(plan, vec![(name, Type::Long)], false)
            }
            TabularOperator::DistinctOperator(of) => {
                let all = of.star_args().next().is_some();
                let mut table = Self::unordered(table);
                if all {
                    // `distinct *, a`: what the other items name, the star has already, or they
                    // make a column of their own.
                    if table.open || of.column_items().next().is_some() {
                        return self.unlowered("distinct", node, table, BoxRows::Some);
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
                let items = self.items(of.column_items(), env, &mut Row::of(&table));
                let mut columns: Columns = Vec::new();
                let mut keys = Vec::new();
                for item in items {
                    let name = fresh(&item.name, |n| columns.iter().any(|(c, _)| c == n));
                    columns.push((name.clone(), item.ty));
                    keys.push((name, item.term));
                }
                table.plan =
                    table
                        .plan
                        .group(Keys::by(keys, MissingKey::Same), Vec::new(), OnEmpty::None);
                Table::new(table.plan, columns, false)
            }
            TabularOperator::TakeOperator(of) => self.first(table, of.count(), env, "take", node),
            TabularOperator::LimitOperator(of) => self.first(table, of.count(), env, "limit", node),
            TabularOperator::TopOperator(of) => {
                let n = of.count();
                let table = self.sorted(table, of.sort_item().into_iter(), env);
                let table = self.first(table, n, env, "top", node);
                if self.ordered {
                    table
                } else {
                    Self::unordered(table)
                }
            }
            TabularOperator::SortOperator(of) => {
                if !self.ordered {
                    self.s.leave_out(span(node), NO_ORDER);
                    return table;
                }
                self.sorted(table, of.sort_items(), env)
            }
            TabularOperator::SampleDistinctOperator(of) => {
                let table = Self::unordered(table);
                let Some(column) = of.column() else {
                    return self.unlowered("sample-distinct", node, table, BoxRows::Any);
                };
                let mut row = Row::of(&table);
                let name = self
                    .title(&column, &row)
                    .unwrap_or_else(|| "Column1".to_owned());
                let (term, ty) = self.term(&column, env, &mut row);
                let keys = Keys::by(vec![(name.clone(), term)], MissingKey::Same);
                let plan = table.plan.group(keys, Vec::new(), OnEmpty::None);
                let table = Table::new(plan, vec![(name, ty)], false);
                self.first(table, of.count(), env, "sample-distinct", node)
            }
            TabularOperator::RenderOperator(_) => {
                self.s
                    .leave_out(span(node), "it draws the rows and changes none");
                table
            }
            TabularOperator::AsOperator(of) => self.named_as(of, table, env).0,
            TabularOperator::UnionOperator(of) => self.union(of, Some(table), env),
            TabularOperator::SummarizeOperator(of) => self.summarized(table, of, env),
            TabularOperator::JoinOperator(of) => {
                let kind = option(of.operator_options(), "kind");
                let on: Vec<Expr> = of.exprs().collect();
                let right = of.tabular_source();
                self.joined(
                    table,
                    right.as_ref(),
                    kind.as_deref(),
                    // `join R where P`: a condition, not pairs of keys.
                    of.where_token().is_none().then_some(on.as_slice()),
                    env,
                    node,
                    false,
                )
            }
            TabularOperator::LookupOperator(of) => {
                let kind = option(of.operator_options(), "kind");
                let kind = kind.unwrap_or_else(|| "leftouter".to_owned());
                let on: Vec<Expr> = of.exprs().collect();
                let right = of.tabular_source();
                self.joined(
                    table,
                    right.as_ref(),
                    Some(&kind),
                    Some(&on),
                    env,
                    node,
                    true,
                )
            }
            TabularOperator::MvExpandOperator(of) => self.expanded_rows(table, of, env),
            TabularOperator::MvApplyOperator(of) => self.applied(table, of, env),
            TabularOperator::ParseOperator(of) => {
                let kind = option(of.operator_options(), "kind");
                let flags = option(of.operator_options(), "flags");
                let parts: Vec<_> = of.parse_parts().collect();
                self.parsed(
                    table,
                    of.column().as_ref(),
                    kind.as_deref(),
                    flags.as_deref(),
                    &parts,
                    false,
                    env,
                    node,
                )
            }
            TabularOperator::ParseWhereOperator(of) => {
                let kind = option(of.operator_options(), "kind");
                let flags = option(of.operator_options(), "flags");
                let parts: Vec<_> = of.parse_parts().collect();
                self.parsed(
                    table,
                    of.column().as_ref(),
                    kind.as_deref(),
                    flags.as_deref(),
                    &parts,
                    true,
                    env,
                    node,
                )
            }
            TabularOperator::ParseKvOperator(of) => {
                let given: Columns = of
                    .datatable_columns()
                    .filter_map(|c| Some((name_of(&c.name()?), self.type_of(c.r#type().as_ref()))))
                    .collect();
                let names: Vec<String> = given.iter().map(|(n, _)| n.clone()).collect();
                let mut table = self.unlowered("parse-kv", node, table, BoxRows::Each);
                table.plan = table.plan.sets(names);
                for (name, ty) in &given {
                    table.set(name, *ty);
                }
                self.never_missing(table)
            }
            TabularOperator::SearchOperator(of) => {
                let exact =
                    option(of.operator_options(), "kind").as_deref() == Some("case_sensitive");
                match of.predicate() {
                    Some(predicate) => self.searched(table, &predicate, exact, env),
                    None => table,
                }
            }
            TabularOperator::KeywordOperator(of) => {
                let name = of.name().map(|t| t.text().to_owned()).unwrap_or_default();
                match (name.as_str(), of.args()) {
                    ("sample", n) => {
                        let table = Self::unordered(table);
                        self.first(table, n, env, "sample", node)
                    }
                    ("invoke", Some(Expr::FunctionCall(call))) => {
                        self.invoked(table, &call, env, node)
                    }
                    _ => self.unlowered(&name, node, table, BoxRows::Any),
                }
            }
            TabularOperator::EvaluateOperator(of) => {
                let plugin = of.plugin().and_then(|p| p.name());
                let name = plugin.map_or_else(|| "evaluate".to_owned(), |t| t.text().to_owned());
                let rows = match name.as_str() {
                    "bag_unpack" => BoxRows::Each,
                    _ => BoxRows::Any,
                };
                self.unlowered(&name, node, table, rows)
            }
            _ => {
                let name = node
                    .first_token()
                    .map(|t| t.text().to_owned())
                    .unwrap_or_default();
                let name = self
                    .text(node)
                    .split_whitespace()
                    .next()
                    .map_or(name, str::to_owned);
                self.unlowered(&name, node, table, BoxRows::Any)
            }
        }
    }

    fn filtered(&mut self, table: Table, of: Option<Expr>, env: &Scope) -> Table {
        let Some(of) = of else { return table };
        let (table, test, gone) = self.over(table, |kql, row| kql.test(&of, env, row));
        Self::dropped(table.with(|plan| plan.filter(test)), gone)
    }

    fn extended(
        &mut self,
        table: Table,
        of: impl Iterator<Item = ColumnItem>,
        env: &Scope,
    ) -> Table {
        let (mut table, items, gone) = self.over(table, |kql, row| kql.items(of, env, row));
        let mut set: Vec<(String, Term)> = Vec::new();
        for item in items {
            table.set(&item.name, item.ty);
            if item.plain {
                continue;
            }
            let name = fresh(&item.name, |n| set.iter().any(|(c, _)| c == n));
            if name != item.name {
                table.set(&name, item.ty);
            }
            set.push((name, item.term));
        }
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
    fn fewer(
        &mut self,
        mut table: Table,
        of: impl Iterator<Item = ColumnRef>,
        keeps: bool,
        node: &SyntaxNode,
    ) -> Table {
        let mut names = Vec::new();
        let mut patterns = Vec::new();
        for one in of {
            match one {
                ColumnRef::NameRef(of) => names.extend(of.name().map(|t| name_of(&t))),
                ColumnRef::ColumnPattern(of) => patterns.push(self.text(of.syntax()).to_owned()),
            }
        }
        let listed =
            |name: &str| names.iter().any(|n| n == name) || patterns.iter().any(|p| like(p, name));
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
            let mut table = self.unlowered(name, node, table, BoxRows::Each);
            table.columns = columns;
            return table;
        }
        let list: Vec<String> = if keeps {
            let order = table.order.iter().map(|(n, ..)| n.clone());
            let unknown = names.iter().filter(|n| table.find(n).is_none()).cloned();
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
            let unknown = names.iter().filter(|n| table.find(n).is_none()).cloned();
            known.chain(unknown).collect()
        };
        table.columns = columns;
        if keeps {
            table.open = false;
            table.with(|plan| plan.project(Vec::new(), list))
        } else {
            table.with(|plan| plan.without(list))
        }
    }

    /// The first rows, in the order there is.
    fn first(
        &mut self,
        table: Table,
        n: Option<Expr>,
        env: &Scope,
        name: &str,
        node: &SyntaxNode,
    ) -> Table {
        let count = n.map(|n| self.term(&n, env, &mut Row::nothing()).0);
        let n = count
            .as_ref()
            .and_then(whole_of)
            .and_then(|n| u32::try_from(n).ok());
        let Some(n) = n else {
            let text = Term::text(self.text(node));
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
    fn sorted(&mut self, table: Table, by: impl Iterator<Item = SortItem>, env: &Scope) -> Table {
        let items: Vec<SortItem> = by.collect();
        let (mut table, set, gone) = self.over(table, |kql, row| {
            let mut set = Vec::new();
            for item in &items {
                let Some(of) = item.expr() else { continue };
                let (term, _) = kql.term(&of, env, row);
                let dir = match item.order().map(|t| t.text().to_owned()).as_deref() {
                    Some("asc" | "granny-asc") => Dir::Asc,
                    _ => Dir::Desc,
                };
                let place = match item.nulls().map(|t| t.text().to_owned()).as_deref() {
                    Some("first") => Place::First,
                    Some("last") => Place::Last,
                    _ if matches!(dir, Dir::Asc) => Place::First,
                    _ => Place::Last,
                };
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
        of: &opentide_kql::ast::SummarizeOperator,
        env: &Scope,
    ) -> Table {
        let node = of.syntax();
        let by = of.by_token().map(|t| t.text_range().start());
        let (aggs, keys): (Vec<ColumnItem>, Vec<ColumnItem>) = of
            .column_items()
            .partition(|i| by.is_none_or(|by| i.syntax().text_range().start() < by));
        let keyed = !keys.is_empty();
        let mut keys = self.items(keys.into_iter(), env, &mut Row::of(&table));
        let mut columns: Columns = Vec::new();
        for key in &mut keys {
            key.name = fresh(&key.name, |n| columns.iter().any(|(c, _)| c == n));
            columns.push((key.name.clone(), key.ty));
        }
        // `arg_max(t, *) by k` is the row itself; the other aggregates stand beside
        // every row of the group before that one is picked.
        let star = aggs.iter().position(|item| {
            star_call(item)
                .is_some_and(|(_, n, _)| matches!(n.as_str(), "arg_max" | "arg_min" | "take_any"))
        });
        if let Some(at) = star
            && keyed
            && let Some((call, name, names)) = star_call(&aggs[at])
        {
            let mut aggs = aggs;
            aggs.remove(at);
            // A name of a key, given to the column compared too, is refused.
            let taken = names.iter().any(|n| keys.iter().any(|k| k.name == *n));
            if taken || names.len() > 1 || (name == "take_any" && !names.is_empty()) {
                return self.unlowered("summarize", node, table, BoxRows::Any);
            }
            let called = names.first().map(String::as_str);
            return self.picked(table, &call, (&name, called), keys, &aggs, env, node);
        }
        let mut row = Row::of(&table);
        row.aggregates = Some(Found {
            aggregates: Vec::new(),
            keyed,
            order: table.order.clone(),
        });
        let mut items: Vec<(String, Term, Type)> = Vec::new();
        let mut count = 0_usize;
        for item in &aggs {
            if star_call(item).is_some() && row.open {
                return self.unlowered("summarize", node, table, BoxRows::Any);
            }
            let made = named_call(item).and_then(|(call, name, names)| {
                let several = matches!(
                    name.as_str(),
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
                let mut made = self.several(&call, &name, &skip, env, &mut row)?;
                for (made, name) in made.iter_mut().zip(names) {
                    made.0 = name;
                }
                Some(made)
            });
            if let Some(made) = made {
                items.extend(made);
                continue;
            }
            let one = match item {
                ColumnItem::Assignment(of) => {
                    let name = of.name().and_then(|n| n.name());
                    self.assignment(name, of.value(), env, &mut row)
                }
                ColumnItem::Expr(of) => {
                    let name = self
                        .title(of, &row)
                        .unwrap_or_else(|| unnamed(&row, &mut count));
                    let (term, ty) = self.term(of, env, &mut row);
                    Item {
                        name,
                        term,
                        ty,
                        plain: false,
                    }
                }
                ColumnItem::TupleAssignment(_) => self.whole_item(item, "Column1"),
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
        Table::new(plan, columns, false)
    }

    /// `summarize arg_max(t, *), … by …`: one row of each group, as it is.
    #[expect(clippy::too_many_arguments, reason = "the parts of one operator")]
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    fn picked(
        &mut self,
        table: Table,
        call: &FunctionCall,
        (name, called): (&str, Option<&str>),
        keys: Vec<Item>,
        others: &[ColumnItem],
        env: &Scope,
        node: &SyntaxNode,
    ) -> Table {
        let first = call.arguments().find_map(|a| match a {
            Argument::Expr(e) if name != "take_any" && !matches!(e, Expr::StarExpr(_)) => Some(e),
            _ => None,
        });
        if others.iter().any(|o| star_call(o).is_some()) {
            return self.unlowered("summarize", node, table, BoxRows::Any);
        }
        let mut row = Row::of(&table);
        let by = first.as_ref().map(|first| {
            let title = self.title(first, &row);
            let title = title.unwrap_or_else(|| format!("{}_", name.trim_start_matches("arg_")));
            let (term, ty) = self.term(first, env, &mut row);
            (title, term, ty)
        });
        // The aggregates beside it, each over its whole group.
        row.aggregates = Some(Found {
            aggregates: Vec::new(),
            keyed: true,
            order: table.order.clone(),
        });
        let items = self.items(others.iter().cloned(), env, &mut row);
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
    /// two, `a_long` and `a_string`.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    fn union(&mut self, of: &UnionOperator, input: Option<Table>, env: &Scope) -> Table {
        let tag = option(of.operator_options(), "withsource")
            .or_else(|| option(of.operator_options(), "with_source"));
        if tag.as_deref() == Some("") {
            // The column has no name, so no module says it.
            return match input {
                Some(input) => self.unlowered("union", of.syntax(), input, BoxRows::Any),
                None => self.no_table("union", of.syntax()),
            };
        }
        let mut legs: Vec<(String, Table)> = Vec::new();
        if let Some(input) = input {
            legs.push(("union_arg0".to_owned(), input));
        }
        for leg in of.union_legs() {
            let default = format!("union_arg{}", legs.len());
            let at = span(leg.syntax());
            legs.push(match &leg {
                UnionLeg::TableRef(of) => match of.table() {
                    Some(name) => {
                        let name = name_of(&name);
                        let table = self.table_named(&name, at, env);
                        let own = env.find(&name).is_none();
                        (if own { name } else { default }, table)
                    }
                    None => (default, self.no_table("a table", of.syntax())),
                },
                UnionLeg::TablePattern(of) => {
                    let name = self.text(of.syntax()).to_owned();
                    let table = self.events(&name, &name);
                    (name, table)
                }
                UnionLeg::QualifiedTable(of) => {
                    (self.text(of.syntax()).to_owned(), self.qualified(of, env))
                }
                UnionLeg::FunctionCall(of) => (default, self.table_call(of, env)),
                UnionLeg::ParenTabular(of) => {
                    let table = match of.tabular_expression() {
                        Some(inner) => self.tabular(&inner, env),
                        None => self.no_table("()", of.syntax()),
                    };
                    (default, table)
                }
            });
        }
        let inner = option(of.operator_options(), "kind").as_deref() == Some("inner");
        let open = legs.iter().any(|(_, t)| t.open);
        let mut all: Vec<(String, Vec<Type>)> = Vec::new();
        for (name, ty) in legs.iter().flat_map(|(_, t)| &t.columns) {
            match all.iter_mut().find(|(n, _)| n == name) {
                Some((_, types)) if types.contains(ty) || *ty == Type::Unknown => {}
                Some((_, types)) if *types == [Type::Unknown] => *types = vec![*ty],
                Some((_, types)) => types.push(*ty),
                None => all.push((name.clone(), vec![*ty])),
            }
        }
        if inner && !open {
            all.retain(|(name, types)| {
                types.len() == 1 && legs.iter().all(|(_, t)| t.find(name).is_some())
            });
        }
        // The two columns of a name that no text of the query reads by either
        // are those of two products' tables: said for those it can read.
        let split: Vec<String> = all
            .iter()
            .filter(|(_, types)| types.len() > 1)
            .map(|(n, _)| n.clone())
            .collect();
        let mut plans = Vec::new();
        for (name, leg) in legs {
            let leg = Self::unordered(leg);
            let mut set = Vec::new();
            let mut gone = Vec::new();
            for column in &split {
                if let Some(ty) = leg.find(column) {
                    set.push((format!("{column}_{}", ty.name()), Term::field(column, None)));
                    gone.push(column.clone());
                }
            }
            if let Some(tag) = &tag {
                set.push((tag.clone(), Term::text(&name)));
            }
            plans.push(if set.is_empty() {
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
                many => {
                    columns.extend(many.iter().map(|ty| (format!("{name}_{}", ty.name()), *ty)));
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
        let table = Table::new(plan, columns, open);
        if alone {
            table
        } else {
            self.never_missing(table)
        }
    }

    /// `join` and `lookup`.
    #[expect(clippy::too_many_arguments, reason = "the parts of one operator")]
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    fn joined(
        &mut self,
        left: Table,
        right: Option<&TabularSource>,
        kind: Option<&str>,
        on: Option<&[Expr]>,
        env: &Scope,
        node: &SyntaxNode,
        looks_up: bool,
    ) -> Table {
        let left = Self::unordered(left);
        let Some(right) = right else {
            return self.unlowered("join", node, left, BoxRows::Any);
        };
        let right = self.source(right, env);
        let right = Self::unordered(right);
        let mut pairs: Vec<(Term, Term)> = Vec::new();
        let mut same: Vec<(String, String)> = Vec::new();
        let paired = on.is_some_and(|on| {
            on.iter()
                .all(|of| self.pairs(of, &left, &right, &mut pairs, &mut same))
        });
        if !paired {
            let name = if looks_up { "lookup" } else { "join" };
            let of = Boxed::new(name, Why::Unsupported, self.whole_text(node));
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
            _ => return self.unlowered("join", node, left, BoxRows::Any),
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
            if on_left(&name) {
                let new = fresh(&name, |n| columns.iter().any(|(c, _)| c == n));
                names.push((name, new.clone()));
                columns.push((new, ty));
            } else {
                columns.push((name, ty));
            }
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
        match super::bare(of) {
            Expr::NameRef(name) => {
                let Some(name) = name.name().map(|t| name_of(&t)) else {
                    return false;
                };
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
            Expr::AndExpr(of) => {
                let mut all = true;
                for part in of.exprs() {
                    all &= self.pairs(&part, left, right, out, same);
                }
                all
            }
            Expr::ComparisonExpr(of) if of.op().is_some_and(|t| t.text() == "==") => {
                let (Some(a), Some(b)) = (of.lhs(), of.rhs()) else {
                    return false;
                };
                let ((Some(("left", a)), Some(("right", b)))
                | (Some(("right", b)), Some(("left", a)))) = (sided(&a), sided(&b))
                else {
                    return false;
                };
                let (at, bt) = (
                    left.find(&a).unwrap_or(Type::Unknown),
                    right.find(&b).unwrap_or(Type::Unknown),
                );
                let to = match (at.is_loose(), bt.is_loose()) {
                    (true, false) => bt,
                    (false, true) => at,
                    _ => Type::Unknown,
                };
                let l = self.converted(Term::field(&a, None), at, to);
                let r = self.converted(Term::field(&b, None), bt, to);
                out.push((l, r));
                same.push((a, b));
                true
            }
            _ => false,
        }
    }

    /// `invoke f(…)`.
    fn invoked(
        &mut self,
        table: Table,
        call: &FunctionCall,
        env: &Scope,
        node: &SyntaxNode,
    ) -> Table {
        let name = call.name().map(|t| name_of(&t)).unwrap_or_default();
        if let Some(Bound::Function(..)) = env.find(&name) {
            let args: Vec<Argument> = call.arguments().collect();
            let table = Self::unordered(table);
            return self.table_function(&name, span(node), &args, Some(table), env);
        }
        let enriches = name == "FileProfile";
        let mut given = Vec::new();
        for arg in call.arguments() {
            if let Argument::Expr(value) = arg {
                let (term, _) = self.term(&value, env, &mut Row::of(&table));
                // Its text names the column whose hashes the function reads.
                let column = (enriches && given.is_empty()).then(|| text_of(&term));
                let read = column.flatten().map(|name| Term::field(name, None));
                given.push(BoxArgument::Of(read.unwrap_or(term)));
            } else {
                given.extend(self.whole_text(arg.syntax()));
            }
        }
        let known = self.catalog.function(&name).is_some() || enriches;
        let why = if known { Why::Closed } else { Why::Unresolved };
        let table = Self::unordered(table);
        // Its page adds columns to the rows, and a row past its limit stays with an
        // empty `ProfileAvailability`. Of the others no page says which rows they keep.
        let rows = if enriches {
            BoxRows::Each
        } else {
            BoxRows::Any
        };
        let plan = Plan::boxed(Boxed::new(&name, why, given), vec![table.plan], rows);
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
        names: &[(String, String)],
        (operator, tagged): (&str, bool),
        at: ByteSpan,
        env: &Scope,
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
            let of = if name.contains('*') {
                Term::field("$source", None)
            } else if env.find(table).is_some() {
                Term::text(&format!("{operator}_arg{n}"))
            } else {
                Term::text(table)
            };
            let table = if env.find(table).is_some() {
                self.table_named(table, at, env)
            } else {
                self.events(name, table)
            };
            let table = tag(Self::unordered(table), of);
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
    fn searched(&mut self, table: Table, of: &Expr, exact: bool, env: &Scope) -> Table {
        let mut row = Row::of(&table);
        row.search = Some(exact);
        let test = self.test(of, env, &mut row);
        table.with(|plan| plan.filter(test))
    }

    /// `mv-expand`.
    fn expanded_rows(
        &mut self,
        table: Table,
        of: &opentide_kql::ast::MvExpandOperator,
        env: &Scope,
    ) -> Table {
        let node = of.syntax();
        let mut index = None;
        for one in of.mv_options() {
            let name = one.name().map(|t| t.text().to_owned()).unwrap_or_default();
            let value = one.value().and_then(|v| v.value()).map(|t| name_of(&t));
            match (name.as_str(), value.as_deref()) {
                ("kind" | "bagexpansion", Some("array")) => {
                    return self.unlowered("mv-expand", node, table, BoxRows::Any);
                }
                ("with_itemindex", Some(name)) => index = Some(name.to_owned()),
                _ => {}
            }
        }
        let items: Vec<_> = of.mv_expand_items().collect();
        let limit = of.limit();
        self.elements(table, &items, index, limit.as_ref(), env, node)
    }

    /// A row for each element of some columns.
    fn elements(
        &mut self,
        table: Table,
        items: &[opentide_kql::ast::MvExpandItem],
        index: Option<String>,
        limit: Option<&Expr>,
        env: &Scope,
        node: &SyntaxNode,
    ) -> Table {
        let most = match limit {
            None => None,
            Some(of) => match whole_of(&self.term(of, env, &mut Row::nothing()).0) {
                Some(n) => Some(n),
                None => return self.unlowered("mv-expand", node, table, BoxRows::Any),
            },
        };
        let mut set = Vec::new();
        let mut gone = Vec::new();
        let mut expand = Vec::new();
        let mut then = Vec::new();
        let mut table = table;
        for (n, item) in items.iter().enumerate() {
            let Some(column) = item.column_item() else {
                continue;
            };
            let mut made = self.items(std::iter::once(column), env, &mut Row::of(&table));
            let Some(made) = made.pop() else { continue };
            let to = item.r#type();
            let to = to.as_ref().map(|t| self.type_of(Some(t)));
            let from = if made.plain {
                made.name.clone()
            } else {
                let hidden = format!("list::{}", n + 1);
                set.push((hidden.clone(), made.term));
                gone.push(hidden.clone());
                hidden
            };
            expand.push((from, made.name.clone()));
            table.set(&made.name, Type::Dyn);
            if let Some(to) = to
                && !to.is_loose()
            {
                let term = self.converted(Term::field(&made.name, None), Type::Dyn, to);
                then.push((made.name.clone(), term));
                table.set(&made.name, to);
            }
        }
        let place = index
            .clone()
            .or_else(|| most.map(|_| "index::1".to_owned()));
        if let Some(index) = &index {
            table.set(index, Type::Long);
        } else if let Some(hidden) = &place {
            gone.push(hidden.clone());
        }
        table.with(|plan| {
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
        })
    }

    /// `mv-apply … on (…)`: a pipeline over the elements of each row's lists.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    fn applied(
        &mut self,
        table: Table,
        of: &opentide_kql::ast::MvApplyOperator,
        env: &Scope,
    ) -> Table {
        let node = of.syntax();
        let mut table = Self::unordered(table);
        let Some(inner) = of.subquery() else {
            return self.unlowered("mv-apply", node, table, BoxRows::Any);
        };
        let mut index = None;
        for one in of.mv_options() {
            let name = one.name().map(|t| t.text().to_owned()).unwrap_or_default();
            if name == "with_itemindex" {
                index = one.value().and_then(|v| v.value()).map(|t| name_of(&t));
            }
        }
        // The lists, and what the inner pipeline can name of the row around it.
        let mut params = Vec::new();
        let mut columns: Columns = Vec::new();
        let mut cells = Vec::new();
        let mut lists = Vec::new();
        let mut gone = Vec::new();
        for item in of.mv_expand_items() {
            let Some(column) = item.column_item() else {
                continue;
            };
            let mut made = self.items(std::iter::once(column), env, &mut Row::of(&table));
            let Some(made) = made.pop() else { continue };
            if columns.iter().any(|(name, _)| *name == made.name) {
                // Two lists of one name: no page says which one the name reads.
                return self.unlowered("mv-apply", node, table, BoxRows::Any);
            }
            if table.find(&made.name).is_some() || made.plain {
                gone.push(made.name.clone());
            }
            let param = format!("row::{}", made.name);
            cells.push(Term::param(&param));
            params.push((param, made.term));
            columns.push((made.name.clone(), Type::Dyn));
            lists.push((made.name, item.r#type().map(|t| self.type_of(Some(&t)))));
        }
        let mut mentioned: Vec<String> = Vec::new();
        for token in inner
            .syntax()
            .descendants_with_tokens()
            .filter_map(rowan::NodeOrToken::into_token)
        {
            if matches!(
                token.kind(),
                opentide_kql::SyntaxKind::IDENT | opentide_kql::SyntaxKind::QUOTED_IDENT
            ) {
                let name = name_of(&token);
                let known = table.find(&name).is_some()
                    || (table.open
                        && env.find(&name).is_none()
                        && self.catalog.function(&name).is_none());
                if known && !mentioned.contains(&name) && !columns.iter().any(|(n, _)| *n == name) {
                    mentioned.push(name);
                }
            }
        }
        for name in mentioned {
            let ty = table.find(&name).unwrap_or(Type::Unknown);
            let param = format!("row::{name}");
            cells.push(Term::param(&param));
            params.push((param, Term::field(&name, None)));
            columns.push((name, ty));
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
                let term = self.converted(Term::field(name, None), Type::Dyn, *to);
                then.push((name.clone(), term));
                rows.set(name, *to);
            }
        }
        if let Some(index) = &index {
            rows.set(index, Type::Long);
        }
        if of.limit().is_some() {
            return self.unlowered("mv-apply", node, table, BoxRows::Any);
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
        let made = self.stages(inner.tabular_operators(), rows, env);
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
    #[expect(clippy::too_many_arguments, reason = "the parts of one operator")]
    fn parsed(
        &mut self,
        table: Table,
        column: Option<&Expr>,
        kind: Option<&str>,
        flags: Option<&str>,
        parts: &[opentide_kql::ast::ParsePart],
        only: bool,
        env: &Scope,
        node: &SyntaxNode,
    ) -> Table {
        let name = if only { "parse-where" } else { "parse" };
        let raw = kind == Some("regex");
        let written = super::parse::pattern(parts, raw, flags, Type::named)
            // Of two captures of one name Kusto makes two columns, which no row
            // of a module has.
            .filter(|written| {
                let names = &written.columns;
                (names.iter().enumerate()).all(|(i, (n, _))| names[..i].iter().all(|(m, _)| m != n))
            });
        let (Some(column), Some(written)) = (column, written) else {
            let mut table = self.unlowered(name, node, table, BoxRows::Each);
            for part in parts {
                if let opentide_kql::ast::ParsePart::ParseColumn(of) = part
                    && let Some(token) = of.name()
                {
                    let ty = of.r#type();
                    let ty = ty.as_ref().map_or(Type::Str, |t| self.type_of(Some(t)));
                    table.set(&name_of(&token), ty);
                }
            }
            return self.never_missing(table);
        };
        let text = self.typed(column, Type::Str, env, &mut Row::of(&table));
        let relaxed = kind == Some("relaxed");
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

/// Whether a stage writes a name of nothing, `['']`. No column of a module has
/// one, and Kusto refuses nearly all of them.
fn nameless(node: &SyntaxNode) -> bool {
    node.descendants_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .any(|t| t.kind() == opentide_kql::SyntaxKind::QUOTED_IDENT && name_of(&t).is_empty())
}

/// A text column, `""` where a row has none.
fn text_or_empty(column: &str) -> Term {
    Term::call("coalesce", vec![Term::field(column, None), Term::text("")])
}

fn list_of(names: &[String]) -> crate::form::Json {
    crate::form::list(names.iter().map(|n| crate::form::text(n)).collect())
}

/// Whether a term is a column of the row, by this name.
pub(super) fn reads(term: &Term, name: &str) -> bool {
    under(term.draft(), "field").and_then(super::scalar::as_text) == Some(name)
        && under(term.draft(), "of").is_none()
}

fn agg_name(of: &Aggregate) -> Option<String> {
    under(of.draft(), "name")
        .and_then(super::scalar::as_text)
        .map(str::to_owned)
}

fn named_as(of: &Aggregate, name: &str) -> bool {
    under(of.draft(), "name").and_then(super::scalar::as_text) == Some(name)
}

/// Whether an argument is `*`.
pub(super) fn is_star(of: &Argument) -> bool {
    matches!(of, Argument::StarArg(_) | Argument::Expr(Expr::StarExpr(_)))
}

/// An item that is a call, by itself or under names: the call, its name, and
/// those.
fn named_call(of: &ColumnItem) -> Option<(FunctionCall, String, Vec<String>)> {
    let (call, names) = match of {
        ColumnItem::Expr(of) => (super::bare(of), Vec::new()),
        ColumnItem::Assignment(of) => (
            super::bare(&of.value()?),
            vec![name_of(&of.name()?.name()?)],
        ),
        ColumnItem::TupleAssignment(of) => (
            super::bare(&of.value()?),
            of.name_tuple()
                .into_iter()
                .flat_map(|t| t.name_refs())
                .filter_map(|n| Some(name_of(&n.name()?)))
                .collect(),
        ),
    };
    let Expr::FunctionCall(call) = call else {
        return None;
    };
    let name = name_of(&call.name()?);
    Some((call, name, names))
}

/// Whether one of the items is a function that makes several columns
/// (`series_stats(a)`), which nothing here lowers. In parentheses, and under
/// no name, it is one column.
fn several_columns(mut items: impl Iterator<Item = ColumnItem>) -> bool {
    items.any(|item| {
        !matches!(&item, ColumnItem::Expr(Expr::ParenExpr(_)))
            && named_call(&item)
                .is_some_and(|(_, name, _)| opentide_kql::schema::returns_several_columns(&name))
    })
}

/// The same, of a call that has a `*`.
fn star_call(of: &ColumnItem) -> Option<(FunctionCall, String, Vec<String>)> {
    named_call(of).filter(|(call, ..)| call.arguments().any(|a| is_star(&a)))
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
fn sided(of: &Expr) -> Option<(&'static str, String)> {
    let Expr::MemberExpr(of) = super::bare(of) else {
        return None;
    };
    let Expr::NameRef(side) = of.object()? else {
        return None;
    };
    let side = match side.name()?.text() {
        "$left" => "left",
        "$right" => "right",
        _ => return None,
    };
    Some((side, name_of(&of.member()?)))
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

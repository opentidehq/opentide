//! The stages of a hunt: each makes a table of the table before it.
//!
//! Verus: out of scope (rule 4): driven from `rowan` trees

use std::collections::HashSet;
use std::mem::take;

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_s1ql::{SyntaxKind, ast, reading};

use crate::form::{
    Argument, Boxed, Constant, Frame, From, Keys, Limit, Plan, Predicate, Term, Why,
};
use crate::words::{BoxRows, Dir, DropKeep, Maps};

use super::call::{Receiver, Windows, called};
use super::expr::{Ctx, Kind, Lower, Scope, field_name, spanned, strip};
use super::literal::{unescape, unquote};
use super::{SOURCE, as_a_rule, aside, place};

/// The pipelines inside one another that are lowered: a join's queries, a
/// union's and a subquery's.
const MOST_PIPELINES: u32 = 4;

/// The rows a query with no `limit` and no `group` gives.
const MOST_ROWS: u32 = 1_000;

/// The most rows a query gives, whatever its `limit`.
const MOST_RESULTS: u32 = 100_000;

/// The rows `limit` with no number keeps.
const LIMIT_ROWS: u32 = 10;

/// A table that stages made: its plan and, where the query names them all, its
/// columns.
pub(super) struct Table {
    pub plan: Plan,
    pub columns: Option<Vec<String>>,
}

impl Lower<'_> {
    /// One query: an initial filter, where it has one, and its stages, with what
    /// they say of its names. The names of the query around it are not its own.
    /// `whole` is a query whose rows SentinelOne gives all of.
    pub(super) fn pipeline(
        &mut self,
        initial: Option<ast::Expr>,
        stages: &[ast::Stage],
        whole: bool,
        at: ByteSpan,
    ) -> (Table, Scope) {
        if self.nesting >= MOST_PIPELINES {
            let boxed = Boxed::new("nesting", Why::Unsupported, vec![self.argument(at)]);
            let plan = Plan::boxed(boxed, Vec::new(), BoxRows::Any);
            let table = Table {
                plan: plan.at(self.session.place(at), self.session.via()),
                columns: None,
            };
            return (table, Scope::default());
        }
        self.nesting += 1;
        let scope = take(&mut self.scope);
        let params = take(&mut self.params);
        let assigned = take(&mut self.assigned);
        let grouping = self.grouping.take();
        let windows = self.windows.take();
        let strict = take(&mut self.strict);
        let table = self.stages(initial, stages, whole, at);
        let passed = std::mem::replace(&mut self.scope, scope);
        self.params = params;
        self.assigned = assigned;
        self.grouping = grouping;
        self.windows = windows;
        self.strict = strict;
        self.nesting -= 1;
        (table, passed)
    }

    // unproved(pending #5247): a hunt's stages come next
    fn stages(
        &mut self,
        initial: Option<ast::Expr>,
        stages: &[ast::Stage],
        whole: bool,
        at: ByteSpan,
    ) -> Table {
        let starts = initial.is_none()
            && matches!(
                stages.first(),
                Some(
                    ast::Stage::DatasetStage(_)
                        | ast::Stage::DatasourceStage(_)
                        | ast::Stage::JoinStage(_)
                        | ast::Stage::UnionStage(_)
                )
            );
        let mut table = Table {
            plan: Plan::source(&[SOURCE.to_owned()]),
            columns: None,
        };
        if let Some(filter) = initial {
            let filter = strip(filter);
            let below = spanned(filter.syntax());
            let part = reading::read(&filter);
            let meets = if as_a_rule(&part) {
                aside(&part, &mut self.session);
                let rule = place::Lower {
                    s: &self.session,
                    query: self.query,
                    language: "powerquery",
                    found: &[],
                };
                rule.holds(&part, true)
            } else {
                self.pred(&filter, Ctx::Filter)
            };
            table.plan = table
                .plan
                .filter(meets)
                .at(self.session.place(below), self.session.via());
        }
        for (index, stage) in stages.iter().enumerate() {
            let below = spanned(stage.syntax());
            let first = starts && index == 0;
            table = self.stage(table, stage, first, &stages[index..], below);
            self.scope.piped = true;
            self.assigned.clear();
            table.plan = self.session.eased(table.plan);
        }
        let limited = stages.iter().any(|stage| {
            matches!(
                stage,
                ast::Stage::LimitStage(_) | ast::Stage::GroupStage(_) | ast::Stage::TopStage(_)
            )
        });
        if !limited && !whole && !self.nolimit {
            let order = self.order();
            table.plan = table
                .plan
                .keep(Limit::by(From::Default, MOST_ROWS), Keys::None, order)
                .at(self.session.place(at), self.session.via());
        }
        table
    }

    fn stage(
        &mut self,
        table: Table,
        stage: &ast::Stage,
        first: bool,
        rest: &[ast::Stage],
        at: ByteSpan,
    ) -> Table {
        match stage {
            ast::Stage::FilterStage(of) => self.filter_stage(table, of, at),
            ast::Stage::ColumnsStage(of) => self.columns(table, of, at),
            ast::Stage::LetStage(of) => self.let_stage(table, of, at),
            ast::Stage::GroupStage(of) => self.group(table, of, at),
            ast::Stage::SortStage(of) => self.sort(table, of, at),
            ast::Stage::LimitStage(of) => self.limit(table, of, at),
            ast::Stage::NolimitStage(_) => {
                self.session
                    .leave_out(at, "nolimit only raises the limits of the query");
                table
            }
            ast::Stage::ParseStage(of) => self.parse(table, of, at),
            ast::Stage::LookupStage(of) => self.lookup(table, of, at),
            ast::Stage::DatasetStage(of) if first => self.dataset(of, &rest[1..], at),
            ast::Stage::JoinStage(of) if first => self.join(table, of, at),
            ast::Stage::UnionStage(of) if first => self.union(table, of, at),
            ast::Stage::DatasourceStage(_) if first => {
                let boxed = Boxed::new("datasource", Why::Closed, vec![self.argument(at)]);
                let plan = Plan::boxed(boxed, Vec::new(), BoxRows::Any)
                    .at(self.session.place(at), self.session.via());
                self.opaque();
                Table {
                    plan,
                    columns: None,
                }
            }
            ast::Stage::SavelookupStage(of) => {
                let name = of
                    .source_names()
                    .next()
                    .map(|name| source_text(&name))
                    .unwrap_or_default();
                let plan = table
                    .plan
                    .write(&name)
                    .at(self.session.place(at), self.session.via());
                let table = Table {
                    plan,
                    columns: None,
                };
                // It returns a row of its own that says what it saved.
                self.boxed_stage(table, "savelookup", Why::Closed, at)
            }
            ast::Stage::TopStage(of) => self.top(table, of, at),
            ast::Stage::TransposeStage(_) => {
                self.boxed_stage(table, "transpose", Why::Unsupported, at)
            }
            ast::Stage::CompareStage(_) => self.boxed_stage(table, "compare", Why::Unsupported, at),
            ast::Stage::DatasetStage(_) => self.boxed_stage(table, "dataset", Why::Closed, at),
            ast::Stage::JoinStage(_) => self.boxed_stage(table, "join", Why::Closed, at),
            ast::Stage::UnionStage(_) => self.boxed_stage(table, "union", Why::Closed, at),
            ast::Stage::DatasourceStage(_) => {
                self.boxed_stage(table, "datasource", Why::Closed, at)
            }
            ast::Stage::UnknownStage(_) => {
                let table = self.boxed_stage(table, "command", Why::Closed, at);
                self.scope.nulls = true;
                table
            }
        }
    }

    /// The text at a place, as the argument of a box.
    pub(super) fn argument(&self, at: ByteSpan) -> Argument {
        Argument::Of(self.term_at(Term::text(self.text_of(at)), at))
    }

    /// The rows are no longer the events', and nothing is known of their
    /// columns.
    fn opaque(&mut self) {
        self.new_table(Vec::new());
        self.scope.capped = true;
    }

    /// A stage that is not lowered: any rows, made from the table before it.
    pub(super) fn boxed_stage(
        &mut self,
        table: Table,
        name: &str,
        why: Why,
        at: ByteSpan,
    ) -> Table {
        let boxed = Boxed::new(name, why, vec![self.argument(at)]);
        let plan = Plan::boxed(boxed, vec![table.plan], BoxRows::Any)
            .at(self.session.place(at), self.session.via());
        self.opaque();
        Table {
            plan,
            columns: None,
        }
    }

    /// Puts the aggregates over the whole table that a stage's expressions
    /// read below it.
    fn windowed(&mut self, mut plan: Plan, at: ByteSpan) -> Plan {
        let Some(windows) = self.windows.take() else {
            return plan;
        };
        for (aggs, frame) in [
            (windows.all, Frame::All),
            (windows.so_far, Frame::Rows(None, Some(0))),
        ] {
            if aggs.is_empty() {
                continue;
            }
            let aggs = aggs
                .into_iter()
                .map(|agg| agg.at(self.session.place(at), self.session.via()))
                .collect();
            let order = self.order();
            plan = plan
                .window(Keys::None, order, frame, aggs)
                .at(self.session.place(at), self.session.via());
        }
        plan
    }

    fn filter_stage(&mut self, table: Table, of: &ast::FilterStage, at: ByteSpan) -> Table {
        let Some(expr) = of.expr() else {
            return self.boxed_stage(table, "filter", Why::Unsupported, at);
        };
        self.windows = Some(Windows::default());
        let meets = self.pred(&expr, Ctx::Filter);
        let plan = self.windowed(table.plan, at);
        let plan = plan
            .filter(meets)
            .at(self.session.place(at), self.session.via());
        Table {
            plan,
            columns: table.columns,
        }
    }

    /// The column an assignment names: its name, else the field or the text it
    /// is.
    pub(super) fn assigned_name(&self, of: &ast::Assignment) -> String {
        if let Some(name) = of.name() {
            return unquote(&name).unwrap_or_else(|| unescape(name.text().trim_matches('`')));
        }
        let Some(value) = of.value() else {
            return String::new();
        };
        if let ast::Expr::Field(field) = &value
            && let Some(name) = field_name(field)
        {
            return name;
        }
        self.text_of(spanned(value.syntax())).to_owned()
    }

    /// `columns a, b = x`: these columns and no others.
    fn columns(&mut self, table: Table, of: &ast::ColumnsStage, at: ByteSpan) -> Table {
        let names: Vec<String> = of.assignments().map(|a| self.assigned_name(&a)).collect();
        if !named_once(&names) {
            return self.boxed_stage(table, "columns", Why::Unsupported, at);
        }
        self.windows = Some(Windows::default());
        let mut set = Vec::new();
        let mut names = Vec::new();
        let mut kinds = Vec::new();
        for one in of.assignments() {
            let name = self.assigned_name(&one);
            let Some(value) = one.value() else { continue };
            kinds.push((name.clone(), self.kind_of(&value)));
            let made = self.kept(&value);
            names.push(name.clone());
            set.push((name, made));
        }
        let plan = self.windowed(table.plan, at);
        // What orders the rows stays beside them, where a column of the
        // module's own holds it.
        let mut keep = Vec::new();
        let order = take(&mut self.scope.order);
        let mut after = Vec::new();
        for (index, (key, dir)) in order.into_iter().enumerate() {
            let hidden = hidden_field(&key);
            if let Some(name) = hidden {
                keep.push(name);
                after.push((key, dir));
            } else {
                let name = format!("$keep{index}");
                set.push((name.clone(), key));
                let read = self.term_at(Term::field(&name, None), at);
                after.push((read, dir));
            }
        }
        let plan = plan
            .project(set, keep)
            .at(self.session.place(at), self.session.via());
        let sorted = self.scope.sorted;
        self.new_table(kinds);
        self.scope.order = after;
        self.scope.sorted = sorted;
        Table {
            plan,
            columns: Some(names),
        }
    }

    /// `let a = x`: new columns beside the row's own.
    fn let_stage(&mut self, table: Table, of: &ast::LetStage, at: ByteSpan) -> Table {
        let names: Vec<String> = of.assignments().map(|a| self.assigned_name(&a)).collect();
        // What assigns nothing would be read and dropped.
        if !named_once(&names) || of.assignments().any(|one| one.value().is_none()) {
            return self.boxed_stage(table, "let", Why::Unsupported, at);
        }
        self.windows = Some(Windows::default());
        let mut set = Vec::new();
        let mut kinds: Vec<(String, Option<Kind>)> = Vec::new();
        let mut expanded = Vec::new();
        let mut copied = Vec::new();
        for one in of.assignments() {
            let name = self.assigned_name(&one);
            let Some(value) = one.value().map(strip) else {
                continue;
            };
            let expands = expanded_array(&value);
            let kind = self.kind_of(&value).filter(|_| expands.is_none());
            if expands.is_some() {
                expanded.push((name.clone(), name.clone()));
            }
            let made = match expands {
                Some(Expanded::Column(column)) => {
                    let column = self.column_name(&column);
                    self.term_at(Term::field(&column, None), at)
                }
                Some(Expanded::Expr(array)) => self.value(&array),
                None => self.kept(&value),
            };
            // Another assignment of this `let` reads a time as a number.
            let read = if kind == Some(Kind::Time) {
                self.nanoseconds(made.again(), spanned(value.syntax()))
            } else {
                made.again()
            };
            self.assigned.insert(name.clone(), read);
            if self.copies(&value) {
                copied.push(name.clone());
            }
            kinds.push((name.clone(), kind));
            set.push((name, made));
        }
        self.assigned.clear();
        let plan = self.windowed(table.plan, at);
        let mut plan = plan.map(set).at(self.session.place(at), self.session.via());
        if !expanded.is_empty() {
            // Measured: an empty array leaves no row.
            plan = plan
                .expand(expanded, DropKeep::Drop, DropKeep::Drop, Maps::One)
                .at(self.session.place(at), self.session.via());
        }
        let mut columns = table.columns;
        for (name, kind) in kinds {
            if let Some(columns) = &mut columns
                && !columns.contains(&name)
            {
                columns.push(name.clone());
            }
            match kind {
                Some(kind) => {
                    self.scope.kinds.insert(name.clone(), kind);
                }
                None => {
                    self.scope.kinds.remove(&name);
                }
            }
            self.scope.copied.remove(&name);
            self.scope.defined.insert(name);
        }
        self.scope.copied.extend(copied);
        Table { plan, columns }
    }

    /// Whether a value is a field of the event as it is, or a copy of one.
    fn copies(&self, of: &ast::Expr) -> bool {
        let ast::Expr::Field(field) = of else {
            return false;
        };
        field_name(field).is_some_and(|name| {
            !self.assigned.contains_key(&name)
                && (self.scope.raw(&name) || self.scope.copied.contains(&name))
        })
    }

    /// What a key of an order is: a text ignores letter case.
    pub(super) fn sort_term(&mut self, of: Term, kind: Option<Kind>, at: ByteSpan) -> Term {
        if matches!(kind, Some(Kind::Number | Kind::Time | Kind::Bool)) {
            return of;
        }
        let why = self.session.profile.unknown("case-mapping");
        let case =
            crate::form::Choice::open(&why, crate::words::Case::Simple, crate::words::Case::Full);
        if kind == Some(Kind::Text) {
            let made = Term::call("lower", vec![of]).with("case", case);
            return self.term_at(made, at);
        }
        let read = self.term_at(Term::call("type_of", vec![of.again()]), at);
        let string = self.term_at(Term::constant(Constant::Text("string".to_owned())), at);
        let text = Predicate::test(
            read,
            crate::form::Op::Eq(None),
            vec![string],
            crate::words::Truth::False,
        );
        let text = self.pred_at(text, at);
        let lower = self.term_at(Term::call("lower", vec![of.again()]).with("case", case), at);
        let made = Term::choose(vec![(text, lower)], Some(of));
        self.term_at(made, at)
    }

    /// `sort a, -b`.
    fn sort(&mut self, table: Table, of: &ast::SortStage, at: ByteSpan) -> Table {
        self.windows = Some(Windows::default());
        let mut set = Vec::new();
        let mut order = Vec::new();
        for (index, key) in of.sort_keys().enumerate() {
            // `sort x desc`: SentinelOne refuses the query.
            if key.direction_token().is_some() {
                return self.boxed_stage(table, "sort", Why::Closed, at);
            }
            let Some(expr) = key.expr().map(strip) else {
                continue;
            };
            let dir = match key.sign() {
                Some(sign) if sign.kind() == SyntaxKind::MINUS => Dir::Desc,
                _ => Dir::Asc,
            };
            let kind = self.kind_of(&expr);
            let value = self.kept(&expr);
            if super::expr::size(value.draft()) > super::expr::MOST_COPIED {
                return self.boxed_stage(table, "sort", Why::Unsupported, at);
            }
            let made = self.sort_term(value, kind, at);
            let name = format!("$sort{index}");
            let read = self.term_at(Term::field(&name, None), at);
            set.push((name, made));
            order.push((read, dir));
        }
        let plan = self.windowed(table.plan, at);
        let plan = plan.map(set).at(self.session.place(at), self.session.via());
        self.scope.order = order;
        self.scope.sorted = true;
        self.scope.capped = true;
        Table {
            plan,
            columns: table.columns,
        }
    }

    /// `limit n`, 10 with no number: the first rows in the order of the table.
    fn limit(&mut self, table: Table, of: &ast::LimitStage, at: ByteSpan) -> Table {
        let number = of
            .number_token()
            .and_then(|token| literal_number(token.text()));
        let limit = match number {
            Some(n) => Limit::stated(n),
            None if of.number_token().is_some() => {
                return self.boxed_stage(table, "limit", Why::Unsupported, at);
            }
            None => Limit::by(From::Default, LIMIT_ROWS),
        };
        let order = self.order();
        let mut plan = table
            .plan
            .keep(limit, Keys::None, order)
            .at(self.session.place(at), self.session.via());
        if number.is_some_and(|n| n > MOST_RESULTS) && !self.nolimit {
            let order = self.order();
            plan = plan
                .keep(Limit::by(From::Engine, MOST_RESULTS), Keys::None, order)
                .at(self.session.place(at), self.session.via());
        }
        self.scope.capped = true;
        self.scope.nulls = true;
        Table {
            plan,
            columns: table.columns,
        }
    }

    /// `dataset 'name'` as the source: a table of the tenant. The module names
    /// the columns the query reads of it.
    fn dataset(&mut self, of: &ast::DatasetStage, rest: &[ast::Stage], at: ByteSpan) -> Table {
        let name = of
            .source_name()
            .map(|name| source_text(&name))
            .unwrap_or_default();
        // A table without a name is none that can be read.
        let plan = if name.is_empty() {
            let boxed = Boxed::new("dataset", Why::Unresolved, vec![self.argument(at)]);
            Plan::boxed(boxed, Vec::new(), BoxRows::Any)
        } else {
            Plan::reference(&name, read_columns(rest))
        };
        let plan = plan.at(self.session.place(at), self.session.via());
        // The table's columns are not the event's.
        self.opaque();
        Table {
            plan,
            columns: None,
        }
    }
}

/// The column of the module's own that a term reads, where it is one.
fn hidden_field(of: &Term) -> Option<String> {
    match &crate::form::under(of.draft(), "field")?.kind {
        opentide_mir::Kind::Str(name) if name.starts_with('$') => Some(name.clone()),
        _ => None,
    }
}

/// What an `x.expand()` or `expand(x)` expands.
enum Expanded {
    Expr(ast::Expr),
    Column(String),
}

/// The array of an `x.expand()` or `expand(x)`.
fn expanded_array(of: &ast::Expr) -> Option<Expanded> {
    let ast::Expr::Call(call) = of else {
        return None;
    };
    let call = called(call);
    if !matches!(call.name.as_str(), "expand" | "array_expand") {
        return None;
    }
    match (call.on, call.args.as_slice()) {
        (None, [array]) => Some(Expanded::Expr(strip(array.clone()))),
        (Some(Receiver::Expr(array)), []) => Some(Expanded::Expr(strip(array))),
        (Some(Receiver::Call(array)), []) => Some(Expanded::Expr(ast::Expr::Call(array))),
        (Some(Receiver::Field(name)), []) => Some(Expanded::Column(name)),
        _ => None,
    }
}

/// The number a `limit` writes.
fn literal_number(of: &str) -> Option<u32> {
    of.replace('_', "").parse::<u32>().ok()
}

/// The name a lookup, a dataset or a table to save is given.
pub(super) fn source_text(of: &ast::SourceName) -> String {
    of.string_token()
        .or_else(|| of.raw_string_token())
        .or_else(|| of.triple_string_token())
        .and_then(|token| unquote(&token))
        .unwrap_or_else(|| of.syntax().text().to_string().trim().to_owned())
}

/// The names that the stages read, up to the first that sets the columns.
fn read_columns(stages: &[ast::Stage]) -> Vec<String> {
    let mut names = Vec::new();
    let mut seen = HashSet::new();
    for stage in stages {
        for node in stage.syntax().descendants() {
            if let Some(field) = ast::Field::cast(node)
                && let Some(name) = field_name(&field)
                && seen.insert(name.clone())
            {
                names.push(name);
            }
        }
        if matches!(
            stage,
            ast::Stage::ColumnsStage(_) | ast::Stage::GroupStage(_) | ast::Stage::TopStage(_)
        ) {
            break;
        }
    }
    names
}

/// Whether every column a stage makes has a name, and each a name of its own.
/// What a query gives otherwise is not known here.
pub(super) fn named_once(names: &[String]) -> bool {
    let mut seen = std::collections::HashSet::new();
    names
        .iter()
        .all(|name| !name.is_empty() && seen.insert(name.as_str()))
}

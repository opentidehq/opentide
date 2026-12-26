//! The advanced form: statements joined by pipes, and the clauses of each.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use std::collections::{HashMap, HashSet};

use opentide_core::ByteSpan;
use opentide_exabeam::ast::{self, Expr, Part, Query};
use opentide_parse::ast::AstNode;

use crate::form::{
    Agg, Aggregate, Argument, Boxed, Choice, From, Keys, Limit, Order, Plan, Term, Why,
};
use crate::words::{
    BoxRows, Dir, KeepTies, ListKey, MissingKey, OnEmpty, PastApply, PastKeep, Place,
};

use super::column::{Column, Holds};
use super::glyphs::{Scalar, unescaped};
use super::patterns::refused;
use super::{Lowering, events, span};

/// The most distinct values `FOREACH` takes.
const FOREACH_VALUES: u32 = 100_000;
/// The column that holds the value `FOREACH` is at.
const EACH: &str = "$each";

/// The columns of an `ORDER-BY`, each with its direction where one is written.
type Sorting = Vec<(String, Option<Dir>)>;

/// A sort that waits for the `keep` that reads it.
pub(super) struct Sorted {
    /// The columns, and which way.
    keys: Sorting,
    at: ByteSpan,
    read: bool,
}

/// One column of a `SELECT`.
struct Selected {
    what: What,
    alias: Option<String>,
}

enum What {
    Star,
    Field(String),
    /// A function of the rows of a group: its name and the field, if any.
    Aggregated(String, Option<String>),
    /// `RGX_EXTRACT`: the field, if any, and the pattern as written.
    Extract(Option<String>, String),
}

/// What a `SELECT` shows.
#[derive(Default)]
struct Shown {
    out: Vec<(String, Column)>,
    aggs: Vec<Aggregate>,
    /// The names of the aggregates.
    counted: Vec<String>,
    star: bool,
}

/// The clauses of a statement.
#[derive(Default)]
struct Clauses {
    filters: Vec<(Expr, ByteSpan)>,
    select: Option<(Vec<Selected>, bool, ByteSpan)>,
    from: Option<(String, ByteSpan)>,
    alias: Option<(String, ByteSpan)>,
    group: Option<(Vec<String>, ByteSpan)>,
    order: Option<(Sorting, ByteSpan)>,
    limit: Option<(u32, ByteSpan)>,
}

impl Clauses {
    fn grouped(&self) -> bool {
        self.group.is_some()
            || self.select.as_ref().is_some_and(|(columns, ..)| {
                columns
                    .iter()
                    .any(|c| matches!(c.what, What::Aggregated(..)))
            })
    }
}

/// How many groups a pattern captures.
fn groups(pattern: &str) -> usize {
    let mut chars = pattern.chars();
    let mut count = 0;
    let mut class = false;
    while let Some(c) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '[' => class = true,
            ']' => class = false,
            '(' if !class => {
                let rest = chars.as_str();
                if !rest.starts_with('?') || rest.starts_with("?P<") || rest.starts_with("?<") {
                    count += 1;
                }
            }
            _ => {}
        }
    }
    count
}

fn column_of(column: &ast::Column) -> Option<Selected> {
    let alias = column
        .alias()
        .and_then(|a| a.word_token())
        .map(|t| t.text().to_owned());
    let what = if column.star_token().is_some() {
        What::Star
    } else if let Some(name) = column.field_name().and_then(|n| n.word_token()) {
        What::Field(name.text().to_owned())
    } else {
        let call = column.aggregate()?;
        let name = call.word_token()?.text().to_ascii_uppercase();
        let fields: Vec<String> = call
            .field_names()
            .filter_map(|n| n.word_token())
            .map(|t| t.text().to_owned())
            .collect();
        let others: Vec<String> = call
            .arguments()
            .iter()
            .map(|t| t.text().to_owned())
            .filter(|t| t != ",")
            .collect();
        if fields.len() > 1 {
            return None;
        }
        let field = fields.into_iter().next();
        if name == "RGX_EXTRACT" {
            let [pattern] = others.as_slice() else {
                return None;
            };
            let pattern = Scalar::read(pattern).body;
            let read = patterns(&pattern);
            if read.is_empty() || read.iter().any(|(pattern, _)| groups(pattern) > 1) {
                return None;
            }
            What::Extract(field, pattern)
        } else {
            let star = matches!(others.as_slice(), [one] if one == "*");
            let known = matches!(name.as_str(), "COUNT" | "MIN" | "MAX" | "SUM" | "AVG");
            let counted = name == "COUNT" && star && field.is_none();
            if !known || !(counted || (others.is_empty() && field.is_some())) {
                return None;
            }
            What::Aggregated(name, field)
        }
    };
    Some(Selected { what, alias })
}

fn order_of(clause: &ast::OrderByClause) -> Sorting {
    let mut keys = Sorting::new();
    for part in clause.syntax().children_with_tokens().skip(1) {
        if let Some(token) = part.as_token() {
            let dir = match token.text().to_ascii_uppercase().as_str() {
                "ASC" => Dir::Asc,
                "DESC" => Dir::Desc,
                _ => continue,
            };
            if let Some(last) = keys.last_mut() {
                last.1 = Some(dir);
            }
        } else if let Some(name) = part
            .into_node()
            .and_then(ast::FieldName::cast)
            .and_then(|n| n.word_token())
        {
            keys.push((name.text().to_owned(), None));
        }
    }
    keys
}

/// The clauses of a statement, `None` where one is written twice or is not
/// read.
fn clauses(statement: &ast::Statement) -> Option<Clauses> {
    fn once<T>(slot: &mut Option<T>, value: T) -> Option<()> {
        slot.replace(value).is_none().then_some(())
    }
    let mut of = Clauses::default();
    for part in statement.parts() {
        match part {
            Part::Filter(filter) => {
                let at = span(filter.syntax());
                of.filters.push((filter.expr()?, at));
            }
            Part::WhereClause(clause) => {
                let at = span(clause.syntax());
                of.filters.push((clause.filter()?.expr()?, at));
            }
            Part::SelectClause(clause) => {
                let distinct = clause
                    .syntax()
                    .children_with_tokens()
                    .filter_map(|p| p.into_token())
                    .any(|t| t.text().eq_ignore_ascii_case("distinct"));
                let columns: Option<Vec<Selected>> =
                    clause.columns().map(|c| column_of(&c)).collect();
                once(&mut of.select, (columns?, distinct, span(clause.syntax())))?;
            }
            Part::FromClause(clause) => {
                let name = clause.table_name()?.word_token()?.text().to_owned();
                once(&mut of.from, (name, span(clause.syntax())))?;
            }
            Part::AsClause(clause) => {
                let name = clause.table_name()?.word_token()?.text().to_owned();
                once(&mut of.alias, (name, span(clause.syntax())))?;
            }
            Part::GroupByClause(clause) => {
                let keys = clause
                    .field_names()
                    .filter_map(|n| n.word_token())
                    .map(|t| t.text().to_owned())
                    .collect();
                once(&mut of.group, (keys, span(clause.syntax())))?;
            }
            Part::OrderByClause(clause) => {
                once(&mut of.order, (order_of(&clause), span(clause.syntax())))?;
            }
            Part::LimitClause(clause) => {
                let rows = clause.word_token()?.text().parse().ok()?;
                once(&mut of.limit, (rows, span(clause.syntax())))?;
            }
        }
    }
    Some(of)
}

impl Lowering<'_> {
    /// The statements, one after the other. `preceded` says that a filter
    /// stands before them.
    pub(super) fn statements(&mut self, mut plan: Plan, queries: &[Query], preceded: bool) -> Plan {
        for (place, query) in queries.iter().enumerate() {
            self.limited = false;
            plan = match query {
                Query::Statement(statement) => self.statement(plan, statement),
                Query::ForeachStatement(each) => self.foreach(plan, each, preceded || place > 0),
            };
            plan = self.session.eased(plan);
        }
        plan
    }

    /// A stage that is not lowered.
    fn unread_stage(&mut self, name: &str, why: Why, plan: Plan, at: ByteSpan) -> Plan {
        let written = self.text(at);
        let of = Boxed::new(name, why, vec![Argument::Of(Term::text(written))]);
        let plan = Plan::boxed(of, vec![plan], BoxRows::Any);
        self.placed_plan(plan, at)
    }

    /// Says why the name of the result just before is not in the module, and
    /// whether a statement reads that result by it.
    fn leave_name(
        &mut self,
        previous: Option<(String, ByteSpan)>,
        from: Option<&(String, ByteSpan)>,
    ) -> bool {
        let Some((given, named)) = previous else {
            return false;
        };
        let read = from.is_some_and(|(name, _)| given.eq_ignore_ascii_case(name));
        let because = if read {
            "the next statement reads the result it names"
        } else {
            "no FROM reads the name"
        };
        self.session.leave_out(named, because);
        read
    }

    fn statement(&mut self, mut plan: Plan, statement: &ast::Statement) -> Plan {
        let at = span(statement.syntax());
        let previous = self.named.take();
        let Some(mut of) = clauses(statement) else {
            self.forget_order();
            self.forget_names();
            if let Some((_, named)) = previous {
                self.session
                    .leave_out(named, "the next stage is a box over the result it names");
            }
            return self.unread_stage("statement", Why::Unsupported, plan, at);
        };
        if of.select.is_none()
            && let Some((keys, at)) = &of.group
        {
            // "Outputs a row for each value": the keys are what it shows.
            let columns = keys.iter().map(|key| Selected {
                what: What::Field(key.clone()),
                alias: None,
            });
            of.select = Some((columns.collect(), false, *at));
        }
        if !self.one_of_a_name(&mut of) {
            self.forget_order();
            self.forget_names();
            self.leave_name(previous, of.from.as_ref());
            return self.unread_stage("SELECT", Why::Unsupported, plan, at);
        }
        if of.grouped() && !self.groups(&of) {
            self.forget_order();
            self.forget_names();
            self.leave_name(previous, of.from.as_ref());
            return self.unread_stage("GROUP-BY", Why::Unsupported, plan, at);
        }
        let read = self.leave_name(previous, of.from.as_ref());
        if let Some((_, at)) = &of.from {
            // The result just before, by the name it was given, is what a
            // statement reads anyway.
            if read {
                self.session
                    .leave_out(*at, "it reads the result just before it");
            } else {
                plan = self.unread_stage("FROM", Why::Unresolved, plan, *at);
                self.forget_order();
                self.forget_names();
            }
        }
        plan = self.extracted(plan, &of);
        let early = self.early_aliases(&of);
        for (expr, at) in std::mem::take(&mut of.filters) {
            let meets = self.meets(expr);
            let filtered = plan.filter(meets);
            plan = self.placed_plan(filtered, at);
            plan = self.session.eased(plan);
        }
        for name in early {
            self.shown.names.retain(|(of, _)| *of != name);
        }
        let mut order = of.order.take();
        if of.select.is_some() {
            // The rows are new ones: an order of the old ones is gone.
            self.forget_order();
            plan = self.selected(plan, &of, order.as_mut());
        }
        if let Some((keys, at)) = order {
            self.forget_order();
            self.order = Some(Sorted {
                keys,
                at,
                read: false,
            });
        }
        if let Some((rows, at)) = of.limit {
            let kept = self.kept(plan, Limit::stated(rows), Keys::None);
            plan = self.placed_plan(kept, at);
            self.limited = true;
        }
        if let Some((name, at)) = of.alias {
            self.named = Some((name, at));
        }
        plan
    }

    /// Whether no two columns of the result share a name, which a row cannot
    /// hold. A column or a key written twice is one.
    fn one_of_a_name(&self, of: &mut Clauses) -> bool {
        if let Some((keys, _)) = &mut of.group {
            let mut seen = HashSet::new();
            keys.retain(|key| seen.insert(self.shown.column(key).name.to_ascii_lowercase()));
        }
        let Some((columns, ..)) = &mut of.select else {
            return true;
        };
        // Each name, with the field it is where it is one.
        let mut names: HashMap<String, Option<String>> = HashMap::new();
        let mut clash = false;
        columns.retain(|column| {
            let field = match &column.what {
                What::Star => return true,
                What::Field(written) => Some(self.shown.column(written).name.to_ascii_lowercase()),
                What::Aggregated(..) | What::Extract(..) => None,
            };
            let Some(name) = column.alias.as_ref().or(match &column.what {
                What::Field(written) => Some(written),
                _ => None,
            }) else {
                return true;
            };
            let name = name.to_ascii_lowercase();
            if let Some(before) = names.get(&name) {
                clash |= field.is_none() || *before != field;
                return false;
            }
            names.insert(name, field);
            true
        });
        !clash
    }

    /// Nothing is known of the columns after a box.
    fn forget_names(&mut self) {
        self.shown = super::column::Shown::default();
    }

    /// The names `AS` gives in a statement whose own filter may not know them:
    /// the guide has a filter read those of `RGX_EXTRACT`, and says nothing of
    /// others. A name that is a field of the event stays that field.
    fn early_aliases(&mut self, of: &Clauses) -> Vec<String> {
        let mut early = Vec::new();
        for column in of.select.iter().flat_map(|(columns, ..)| columns) {
            let Some(alias) = &column.alias else { continue };
            let name = alias.to_ascii_lowercase();
            if matches!(column.what, What::Extract(..))
                || self.shown.has(&name)
                || Column::of_event(alias).holds != Holds::Unknown
            {
                continue;
            }
            self.shown
                .names
                .push((name.clone(), Column::unsaid(alias, "alias_in_where")));
            early.push(name);
        }
        early
    }

    /// Whether a grouping statement is one this lowering reads.
    fn groups(&mut self, of: &Clauses) -> bool {
        let Some((columns, distinct, _)) = &of.select else {
            return false;
        };
        let keys: Vec<String> = of
            .group
            .as_ref()
            .map(|(keys, _)| keys.iter().map(|k| self.shown.column(k).name).collect())
            .unwrap_or_default();
        let grouped = |name: &str| keys.iter().any(|k| k.eq_ignore_ascii_case(name));
        let mut selected = 0;
        for column in columns {
            match &column.what {
                What::Star => return false,
                What::Aggregated(..) => {}
                What::Field(name) => {
                    let name = self.shown.column(name).name;
                    if !grouped(&name) {
                        return false;
                    }
                    selected += 1;
                }
                What::Extract(..) => {
                    if !column.alias.as_deref().is_some_and(grouped) {
                        return false;
                    }
                    selected += 1;
                }
            }
        }
        // DISTINCT changes nothing when every key is shown.
        !distinct || selected >= keys.len()
    }

    /// The columns `RGX_EXTRACT` adds, under the filter, which may read them.
    fn extracted(&mut self, plan: Plan, of: &Clauses) -> Plan {
        let Some((columns, _, at)) = &of.select else {
            return plan;
        };
        let at = *at;
        let mut set = Vec::new();
        for (place, column) in columns.iter().enumerate() {
            let What::Extract(field, pattern) = &column.what else {
                continue;
            };
            let name = column
                .alias
                .clone()
                .unwrap_or_else(|| unnamed(columns, place));
            let value = match field {
                Some(field) => {
                    let field = self.shown.column(field);
                    let mut read = patterns(pattern)
                        .into_iter()
                        .map(|(pattern, folds)| self.captured(&field, &pattern, folds));
                    match (read.next(), read.next()) {
                        (Some(one), Some(other)) => {
                            Term::open(&self.profile.unknown("regex_backslash"), one, other)
                        }
                        (Some(one), None) => one,
                        _ => continue,
                    }
                }
                // The raw log, which the fields of an event need not have.
                None => Term::boxed(Boxed::new(
                    "RGX_EXTRACT",
                    Why::Unsupported,
                    vec![Argument::Row, Argument::Of(Term::text(pattern))],
                )),
            };
            set.push((
                name.clone(),
                value.at(self.session.place(at), self.session.via()),
            ));
            self.shown
                .names
                .push((name.to_ascii_lowercase(), Column::new(name, Holds::Text)));
        }
        if set.is_empty() {
            return plan;
        }
        let mapped = plan.map(set);
        self.placed_plan(mapped, at)
    }

    /// What a pattern of `RGX_EXTRACT` takes from a field.
    fn captured(&self, field: &Column, pattern: &str, folds: bool) -> Term {
        let of = |group: u32| {
            Term::call("capture", vec![field.term()])
                .with("pattern", pattern)
                .with("dialect", "re2")
                .with("case", if folds { "simple" } else { "exact" })
                .with("group", group)
        };
        if groups(pattern) == 0 {
            of(0)
        } else {
            Term::open(&self.profile.unknown("extract_group"), of(0), of(1))
        }
    }

    /// The columns a `SELECT` shows, each with what it is read from and what
    /// it holds, and the aggregates among them.
    fn shown(&mut self, columns: &[Selected], at: ByteSpan) -> Shown {
        let mut shown = Shown::default();
        for (place, column) in columns.iter().enumerate() {
            let alias = column.alias.clone();
            match &column.what {
                What::Star => shown.star = true,
                What::Field(written) => {
                    let from = self.shown.column(written);
                    let name = alias.unwrap_or_else(|| {
                        if from.name.starts_with('$') {
                            written.clone()
                        } else {
                            from.name.clone()
                        }
                    });
                    shown.out.push((name, from));
                }
                What::Extract(..) => {
                    let name = alias.unwrap_or_else(|| unnamed(columns, place));
                    let from = self.shown.column(&name);
                    shown.out.push((name, from));
                }
                What::Aggregated(function, field) => {
                    let name = alias.unwrap_or_else(|| unnamed(columns, place));
                    let field = field.as_ref().map(|f| self.shown.column(f));
                    let holds = match (function.as_str(), &field) {
                        ("MIN" | "MAX", Some(field)) => field.holds,
                        _ => Holds::Number,
                    };
                    let agg = match (function.as_str(), field.map(|f| f.term())) {
                        (_, None) => Agg::Rows,
                        ("COUNT", Some(f)) => Agg::Count(f),
                        ("MIN", Some(f)) => Agg::Min(f),
                        ("MAX", Some(f)) => Agg::Max(f),
                        ("SUM", Some(f)) => Agg::Sum(f),
                        (_, Some(f)) => Agg::Avg(f),
                    };
                    let agg = Aggregate::new(&name, agg);
                    let agg = agg.at(self.session.place(at), self.session.via());
                    shown.aggs.push(agg);
                    shown.counted.push(name.clone());
                    let from = Column::new(name.clone(), holds);
                    shown.out.push((name, from));
                }
            }
        }
        shown
    }

    /// `SELECT`, with the group it asks for.
    fn selected(
        &mut self,
        plan: Plan,
        of: &Clauses,
        order: Option<&mut (Sorting, ByteSpan)>,
    ) -> Plan {
        let Some((columns, distinct, at)) = &of.select else {
            return plan;
        };
        let at = *at;
        let shown = self.shown(columns, at);
        let (star, grouped) = (shown.star, of.grouped());
        if *distinct && star && !grouped {
            self.forget_names();
            return self.unread_stage("DISTINCT", Why::Unsupported, plan, at);
        }
        let mut set = Vec::new();
        let mut keep = Vec::new();
        for (name, from) in &shown.out {
            if shown.counted.contains(name) || (*name == from.name && from.unsaid.is_none()) {
                keep.push(name.clone());
            } else {
                set.push((name.clone(), self.beside_star(star, name, from)));
            }
        }
        // The columns a group has, which is every row's where there is none.
        let keys: Vec<Column> = if grouped {
            let written = of.group.as_ref().map_or(&[][..], |(keys, _)| keys);
            written.iter().map(|k| self.shown.column(k)).collect()
        } else if *distinct {
            // A field that is shown under two names is one key.
            let mut seen = HashSet::new();
            (shown.out.iter())
                .filter(|(_, from)| seen.insert(from.name.to_ascii_lowercase()))
                .map(|(_, from)| from.clone())
                .collect()
        } else {
            Vec::new()
        };
        if let Some((order, _)) = order
            && !star
        {
            let only = (grouped || *distinct).then_some(&keys);
            self.carry(order, &shown.out, only, &mut set);
        }
        let plan = if grouped {
            let group_at = of.group.as_ref().map_or(at, |(_, at)| *at);
            let plan = self.group(plan, &keys, shown.aggs, group_at);
            if keys.is_empty() {
                plan
            } else {
                let project = plan.project(set, keep);
                self.placed_plan(project, at)
            }
        } else if *distinct {
            let plan = self.group(plan, &keys, Vec::new(), at);
            if set.is_empty() {
                plan
            } else {
                let project = plan.project(set, keep);
                self.placed_plan(project, at)
            }
        } else if star {
            let made = plan.map(set);
            self.placed_plan(made, at)
        } else {
            let made = plan.project(set, keep);
            self.placed_plan(made, at)
        };
        if !star {
            self.shown.names.clear();
            self.shown.closed = true;
        }
        let mut hidden = Vec::new();
        for (name, from) in shown.out {
            if name.starts_with('$') {
                hidden.push(Argument::Of(Term::field(&name, None)));
                continue;
            }
            self.shown
                .names
                .push((name.to_ascii_lowercase(), Column::new(name, from.holds)));
        }
        if hidden.is_empty() {
            return plan;
        }
        // The columns are there, and nobody says what they are called.
        let named = Boxed::new("column name", Why::Unresolved, hidden);
        let named = Plan::boxed(named, vec![plan], BoxRows::Each);
        self.placed_plan(named, at)
    }

    /// A sort by a column that the result does not show keeps it under a name
    /// of the module's own. `keys` are those of a group, or of a
    /// DISTINCT, which has no other columns.
    fn carry(
        &self,
        order: &mut [(String, Option<Dir>)],
        out: &[(String, Column)],
        keys: Option<&Vec<Column>>,
        set: &mut Vec<(String, Term)>,
    ) {
        for (place, (name, _)) in order.iter_mut().enumerate() {
            if out
                .iter()
                .any(|(shown, _)| shown.eq_ignore_ascii_case(name))
            {
                continue;
            }
            let from = self.shown.column(name);
            // A column the result shows under another name is read from there.
            if let Some((shown, _)) = out.iter().find(|(_, c)| c.name == from.name) {
                name.clone_from(shown);
                continue;
            }
            let from = match keys {
                Some(keys) if !keys.iter().any(|k| k.name == from.name) => {
                    Column::unsaid(name, "not_selected")
                }
                _ => from,
            };
            let kept = format!("$s{place}");
            set.push((kept.clone(), from.term()));
            *name = kept;
        }
    }

    /// The value of a column under the name `AS` gives it. Where `*` has a
    /// column of that name too, no page says whose value stays.
    fn beside_star(&self, star: bool, name: &str, from: &Column) -> Term {
        let there = self.shown.column(name);
        let known = there.holds != Holds::Unknown || self.shown.has(name);
        if star && known {
            let why = self.profile.unknown("alias_beside_star");
            Term::open(&why, from.term(), there.term())
        } else {
            from.term()
        }
    }

    /// A `group` by some columns.
    fn group(&mut self, plan: Plan, keys: &[Column], aggs: Vec<Aggregate>, at: ByteSpan) -> Plan {
        let mut lists = false;
        let by: Vec<(String, Term)> = keys
            .iter()
            .map(|key| {
                lists |= key.holds == Holds::List;
                let term = match key.holds {
                    Holds::Text | Holds::Unknown | Holds::List => Term::open(
                        &self.profile.unknown("group_case"),
                        key.term(),
                        Term::call("lower", vec![key.term()]).with("case", "simple"),
                    ),
                    _ => key.term(),
                };
                (key.name.clone(), term)
            })
            .collect();
        let empty = Choice::open(
            &self.profile.unknown("empty_aggregate"),
            OnEmpty::Row,
            OnEmpty::None,
        );
        let keys = if by.is_empty() {
            Keys::None
        } else {
            let missing = Choice::open(
                &self.profile.unknown("group_missing"),
                MissingKey::Same,
                MissingKey::Drop,
            );
            let list: Choice<ListKey> = if lists {
                let why = self.profile.unknown("list_elements");
                Choice::open(&why, ListKey::Each, ListKey::Whole)
            } else {
                ListKey::Whole.into()
            };
            Keys::By(by, missing, Some(list))
        };
        let grouped = plan.group(keys, aggs, empty);
        self.placed_plan(grouped, at)
    }

    /// The first rows, in the order at hand.
    pub(super) fn kept(&mut self, plan: Plan, rows: Limit<u32>, per: Keys<Term>) -> Plan {
        let mut order = Order::default();
        if let Some(sorted) = &mut self.order {
            sorted.read = true;
            for (column, dir) in &sorted.keys {
                let by = if column.starts_with('$') {
                    Term::field(column, None)
                } else {
                    self.shown.column(column).term()
                };
                let dir: Choice<Dir> = match dir {
                    Some(dir) => (*dir).into(),
                    None => Choice::open(
                        &self.profile.unknown("order_direction"),
                        Dir::Asc,
                        Dir::Desc,
                    ),
                };
                let nulls = Choice::open(
                    &self.profile.unknown("order_nulls"),
                    Place::Last,
                    Place::First,
                );
                let by = by.at(self.session.place(sorted.at), self.session.via());
                order.0.push((by, dir, nulls));
            }
        }
        plan.keep(rows, per, order)
            .past(PastKeep::Cut)
            .ties(KeepTies::Pick)
    }

    /// Drops the order at hand, saying so where nothing read it.
    pub(super) fn forget_order(&mut self) {
        if let Some(sorted) = self.order.take()
            && !sorted.read
        {
            self.session
                .leave_out(sorted.at, "no LIMIT reads the order");
        }
    }

    /// `FOREACH field [ … ]`: the sub-query for each value of the field.
    fn foreach(&mut self, plan: Plan, each: &ast::ForeachStatement, preceded: bool) -> Plan {
        let at = span(each.syntax());
        self.forget_order();
        if let Some((_, named)) = self.named.take() {
            self.session.leave_out(named, "no FROM reads the name");
        }
        let field = each.field_name().and_then(|n| n.word_token());
        let inner = match each.query() {
            Some(Query::Statement(statement)) => Some(statement),
            _ => None,
        };
        let limit = each
            .limit_clause()
            .map(|c| (c.word_token().and_then(|t| t.text().parse().ok()), c));
        let readable = inner.as_ref().and_then(clauses).is_some_and(|of| {
            !of.grouped()
                && of.order.is_none()
                && of.from.is_none()
                && of.alias.is_none()
                && !of.select.as_ref().is_some_and(|(_, distinct, _)| *distinct)
        });
        let (Some(field), Some(inner), true) = (field, inner, readable && preceded) else {
            self.forget_names();
            return self.unread_stage("FOREACH", Why::Unsupported, plan, at);
        };
        if matches!(limit, Some((None, _))) {
            self.forget_names();
            return self.unread_stage("FOREACH", Why::Unsupported, plan, at);
        }
        let column = self.shown.column(field.text());
        let values = Keys::By(
            vec![(EACH.to_owned(), column.term())],
            MissingKey::Drop.into(),
            Some(ListKey::Each.into()),
        );
        let values = plan.group(values, Vec::new(), OnEmpty::None);
        let values = self.placed_plan(values, at);

        self.forget_names();
        self.each = Some(field.text().to_owned());
        let source = self.placed_plan(events(), at);
        let sub = self.statement(source, &inner);
        self.forget_order();
        self.each = None;
        if let Some((_, named)) = self.named.take() {
            self.session.leave_out(named, "no FROM reads the name");
        }
        self.limited = false;

        let made = values
            .apply(vec![("v".to_owned(), Term::field(EACH, None))], sub, false)
            .runs(Limit::by(From::Engine, FOREACH_VALUES), PastApply::Cut);
        let mut made = self.placed_plan(made, at);
        if let Some((Some(rows), clause)) = limit {
            let at = span(clause.syntax());
            let per = Term::open(
                &self.profile.unknown("foreach_limit"),
                Term::text("all"),
                Term::field(EACH, None),
            );
            let per = Keys::by(vec![per], MissingKey::Same);
            let kept = self.kept(made, Limit::stated(rows), per);
            made = self.placed_plan(kept, at);
            self.limited = true;
        }
        made
    }
}

/// The name of a column that the query gives none. "Count columns default to a
/// heading of `f0_`", which says nothing of a second one, nor of
/// `RGX_EXTRACT`: those get a name of the module's own.
fn unnamed(columns: &[Selected], place: usize) -> String {
    let nameless = |c: &Selected| {
        c.alias.is_none() && matches!(c.what, What::Aggregated(..) | What::Extract(..))
    };
    let alone = columns.iter().filter(|c| nameless(c)).count() == 1;
    let counted = columns
        .get(place)
        .is_some_and(|c| matches!(c.what, What::Aggregated(..)));
    if alone && counted {
        "f0_".to_owned()
    } else {
        format!("$f{place}")
    }
}

/// The patterns RE2 may be given for a written one, each with whether it begins with
/// `(?i)`, which is then left out.
fn patterns(written: &str) -> Vec<(String, bool)> {
    let mut out = vec![unescaped(written)];
    if written.contains(r"\\") {
        out.push(written.to_owned());
    }
    out.into_iter()
        .filter(|pattern| !refused(pattern))
        .map(|pattern| match pattern.strip_prefix("(?i)") {
            Some(rest) => (rest.to_owned(), true),
            None => (pattern, false),
        })
        .collect()
}

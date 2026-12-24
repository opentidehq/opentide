//! The advanced form: statements joined by pipes, and the clauses of each.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use opentide_core::ByteSpan;
use opentide_exabeam::ast::{self, Expr, Part, Query};
use opentide_exabeam::check::{re2_refusal, unescape};
use opentide_parse::ast::AstNode;

use crate::form::{
    Agg, Aggregate, Argument, Boxed, Choice, From, Keys, Limit, Order, Plan, Term, Why, under,
};
use crate::words::{
    BoxRows, Dir, KeepTies, ListKey, MissingKey, OnEmpty, PastApply, PastKeep, Place,
};

use super::value::{Column, Holds, Scalar};
use super::{Lowering, events, span};

/// The most distinct values `FOREACH` takes.
const FOREACH_VALUES: u32 = 100_000;
/// How many nodes stand over each other before those below get a name.
const DEEPEST_PLAN: usize = 8;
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
    /// `RGX_EXTRACT`: the field, if any, the pattern and the group.
    Extract(Option<String>, String, Option<u32>),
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
            let pattern = unescape(&Scalar::read(pattern).body);
            if re2_refusal(&pattern).is_some() {
                return None;
            }
            let group = match groups(&pattern) {
                0 => Some(0),
                1 => None,
                _ => return None,
            };
            What::Extract(field, pattern, group)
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
            plan = self.eased(plan);
        }
        plan
    }

    /// The same plan, or, when many nodes stand over each other, a reference to
    /// it by a name: the checker of a module recurses once a node, and the
    /// session's own limit is more than a stack of 1 MB takes in a debug build.
    fn eased(&mut self, plan: Plan) -> Plan {
        let mut deep = 0;
        let mut node = plan.draft();
        while let Some(input) = under(node, "input") {
            node = input;
            deep += 1;
        }
        if deep < DEEPEST_PLAN {
            return plan;
        }
        self.parts += 1;
        let name = format!("part::{}", self.parts);
        self.session.plan(&name, plan, false)
    }

    /// A stage that is not lowered.
    fn unread_stage(&mut self, name: &str, why: Why, plan: Plan, at: ByteSpan) -> Plan {
        let written = self.text(at);
        let of = Boxed::new(name, why, vec![Argument::Of(Term::text(written))]);
        let plan = Plan::boxed(of, vec![plan], BoxRows::Any);
        self.placed_plan(plan, at)
    }

    fn statement(&mut self, mut plan: Plan, statement: &ast::Statement) -> Plan {
        let at = span(statement.syntax());
        let previous = self.named.take();
        let Some(mut of) = clauses(statement) else {
            self.forget_order();
            self.names.clear();
            return self.unread_stage("statement", Why::Unsupported, plan, at);
        };
        if of.grouped() && !self.groups(&of) {
            self.forget_order();
            self.names.clear();
            return self.unread_stage("GROUP-BY", Why::Unsupported, plan, at);
        }
        if let Some((name, at)) = &of.from {
            // The result just before, by the name it was given, is what a
            // statement reads anyway.
            if previous
                .as_ref()
                .is_some_and(|(given, _)| given.eq_ignore_ascii_case(name))
            {
                if let Some((_, named)) = previous {
                    self.session
                        .leave_out(named, "the next statement reads the result it names");
                }
                self.session
                    .leave_out(*at, "it reads the result just before it");
            } else {
                plan = self.unread_stage("FROM", Why::Unresolved, plan, *at);
            }
        } else if let Some((_, named)) = previous {
            self.session.leave_out(named, "no FROM reads the name");
        }
        plan = self.extracted(plan, &of);
        for (expr, at) in std::mem::take(&mut of.filters) {
            let meets = self.predicate(expr, 0);
            let filtered = plan.filter(meets);
            plan = self.placed_plan(filtered, at);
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

    /// Whether a grouping statement is one this lowering reads.
    fn groups(&mut self, of: &Clauses) -> bool {
        let Some((columns, distinct, _)) = &of.select else {
            return false;
        };
        let keys: Vec<String> = of
            .group
            .as_ref()
            .map(|(keys, _)| keys.iter().map(|k| self.column(k).name).collect())
            .unwrap_or_default();
        let grouped = |name: &str| keys.iter().any(|k| k.eq_ignore_ascii_case(name));
        let mut selected = 0;
        for column in columns {
            match &column.what {
                What::Star => return false,
                What::Aggregated(..) => {}
                What::Field(name) => {
                    let name = self.column(name).name;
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
            let What::Extract(field, pattern, group) = &column.what else {
                continue;
            };
            let name = column
                .alias
                .clone()
                .unwrap_or_else(|| unnamed(columns, place));
            let value = match field {
                Some(field) => {
                    let field = self.column(field);
                    let captured = |group: u32| {
                        Term::call("capture", vec![field.term()])
                            .with("pattern", pattern.as_str())
                            .with("dialect", "re2")
                            .with("case", "exact")
                            .with("group", group)
                    };
                    match group {
                        Some(group) => captured(*group),
                        None => Term::open(
                            &self.profile.unknown("extract_group"),
                            captured(0),
                            captured(1),
                        ),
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
            self.names.insert(
                name.to_ascii_lowercase(),
                Column {
                    name,
                    holds: Holds::Text,
                },
            );
        }
        if set.is_empty() {
            return plan;
        }
        let mapped = plan.map(set);
        self.placed_plan(mapped, at)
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
                    let from = self.column(written);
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
                    let from = self.column(&name);
                    shown.out.push((name, from));
                }
                What::Aggregated(function, field) => {
                    let name = alias.unwrap_or_else(|| unnamed(columns, place));
                    let field = field.as_ref().map(|f| self.column(f));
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
                    let from = Column {
                        name: name.clone(),
                        holds,
                    };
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
            return self.unread_stage("DISTINCT", Why::Unsupported, plan, at);
        }
        let mut set = Vec::new();
        let mut keep = Vec::new();
        for (name, from) in &shown.out {
            if shown.counted.contains(name) || *name == from.name {
                keep.push(name.clone());
            } else {
                set.push((name.clone(), from.term()));
            }
        }
        // The columns a group has, which is every row's where there is none.
        let keys: Vec<Column> = if grouped {
            let written = of.group.as_ref().map_or(&[][..], |(keys, _)| keys);
            written.iter().map(|k| self.column(k)).collect()
        } else if *distinct {
            shown.out.iter().map(|(_, from)| from.clone()).collect()
        } else {
            Vec::new()
        };
        if let Some((order, _)) = order
            && !star
        {
            carry(order, &shown.out, &keys, &mut set);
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
            self.names.clear();
        }
        for (name, from) in shown.out {
            let holds = from.holds;
            self.names
                .insert(name.to_ascii_lowercase(), Column { name, holds });
        }
        plan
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
                let column = self
                    .names
                    .get(&column.to_ascii_lowercase())
                    .map_or_else(|| carried_or(column), |c| c.name.clone());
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
                let by = Term::field(&column, None)
                    .at(self.session.place(sorted.at), self.session.via());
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
            self.names.clear();
            return self.unread_stage("FOREACH", Why::Unsupported, plan, at);
        };
        if matches!(limit, Some((None, _))) {
            self.names.clear();
            return self.unread_stage("FOREACH", Why::Unsupported, plan, at);
        }
        let column = self.column(field.text());
        let values = Keys::By(
            vec![(EACH.to_owned(), column.term())],
            MissingKey::Drop.into(),
            Some(ListKey::Each.into()),
        );
        let values = plan.group(values, Vec::new(), OnEmpty::None);
        let values = self.placed_plan(values, at);

        let outer = std::mem::take(&mut self.names);
        self.each = Some(field.text().to_owned());
        let source = self.placed_plan(events(), at);
        let sub = self.statement(source, &inner);
        self.forget_order();
        self.each = None;
        if let Some((_, named)) = self.named.take() {
            self.session.leave_out(named, "no FROM reads the name");
        }
        drop(outer);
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

/// The column an `ORDER-BY` names that is no column of the result by name.
fn carried_or(written: &str) -> String {
    if written.starts_with('$') {
        written.to_owned()
    } else {
        Column::of_event(written).name
    }
}

/// The name of a column that the query gives none: `f0_`, then `f1_`.
fn unnamed(columns: &[Selected], place: usize) -> String {
    let before = columns
        .iter()
        .take(place)
        .filter(|c| c.alias.is_none() && !matches!(c.what, What::Field(_) | What::Star))
        .count();
    format!("f{before}_")
}

/// A sort by a column that the result does not show keeps it under a name of
/// the module's own.
fn carry(
    order: &mut [(String, Option<Dir>)],
    out: &[(String, Column)],
    keys: &[Column],
    set: &mut Vec<(String, Term)>,
) {
    for (place, (name, _)) in order.iter_mut().enumerate() {
        if out
            .iter()
            .any(|(shown, _)| shown.eq_ignore_ascii_case(name))
        {
            continue;
        }
        let from = Column::of_event(name);
        let from = keys
            .iter()
            .find(|k| k.name.eq_ignore_ascii_case(&from.name))
            .cloned()
            .unwrap_or(from);
        // A column the result shows under another name is read from there.
        if let Some((shown, _)) = out.iter().find(|(_, c)| c.name == from.name) {
            name.clone_from(shown);
            continue;
        }
        let kept = format!("$s{place}");
        set.push((kept.clone(), from.term()));
        *name = kept;
    }
}

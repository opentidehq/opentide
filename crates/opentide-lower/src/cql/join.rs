//! `join()`, `selfJoinFilter()`, `match()` and `defineTable()`.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_cql::ast;
use opentide_parse::ast::AstNode;

use crate::form::{Choice, Constant, From, Keys, Limit, Op, Order, Plan, Predicate, Term};
use crate::words::{Case, Clash, JoinKind, MissingKey, Truth, Wildcards};

use super::args::{Arg, Call};
use super::{DEPTH, Flow, Lowerer, SOURCE};

/// The rows of a subquery `join()` reads unless told.
const SUBQUERY_ROWS: u32 = 100_000;

/// A table `defineTable()` made.
pub(super) struct Table {
    /// Its plan, until something reads it.
    pub plan: Option<Plan>,
    pub columns: Vec<String>,
    pub at: ByteSpan,
}

/// The pipeline of a `{ ... }` argument.
fn subquery(arg: &Arg) -> Option<ast::Pipeline> {
    match &arg.expr {
        Some(ast::Expr::Subquery(sub)) => sub.pipeline(),
        _ => None,
    }
}

impl Lowerer<'_> {
    /// The names written for a parameter.
    fn listed(&self, call: &Call, parameter: &str) -> Option<Vec<String>> {
        call.all(parameter)
            .iter()
            .map(|a| a.literal(self.query))
            .collect()
    }

    /// A pipeline of its own over the events.
    fn inner(&mut self, pipeline: &ast::Pipeline) -> Flow {
        let at = super::text::span(pipeline.syntax());
        let source = self.at(Plan::source(&[SOURCE.to_owned()]), at);
        let mut flow = Flow::new(source);
        self.depth += 1;
        self.pipeline(pipeline, &mut flow);
        self.depth -= 1;
        flow
    }

    /// `join()`, or `!join()`.
    pub(super) fn join(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if !self.joined(call, flow, at, None) {
            self.box_call(call, flow, at);
        }
    }

    /// Whether the join is one that is lowered.
    pub(super) fn joined(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
        negated: Option<ByteSpan>,
    ) -> bool {
        if self.depth >= DEPTH / 4
            || !call.only(&["query", "field", "key", "include", "mode", "max", "limit"])
        {
            return false;
        }
        let number = |of: &Self, parameter: &str, default: u32| match call.get(parameter) {
            None => Some(Limit::by(From::Default, default)),
            Some(a) => a.literal(of.query)?.parse().ok().map(Limit::stated),
        };
        let (Some(pipeline), Some(fields), Some(keys), Some(include), Some(max), Some(rows)) = (
            call.get("query").and_then(subquery),
            self.listed(call, "field"),
            self.listed(call, "key"),
            self.listed(call, "include"),
            number(self, "max", 1),
            number(self, "limit", SUBQUERY_ROWS),
        ) else {
            return false;
        };
        let keys = if keys.is_empty() {
            fields.clone()
        } else {
            keys
        };
        if fields.is_empty()
            || fields.len() != keys.len()
            || (negated.is_some() && !include.is_empty())
        {
            return false;
        }
        let left = match call.literal(self.query, "mode").as_deref() {
            None if call.get("mode").is_none() => false,
            Some("inner") => false,
            Some("left") if negated.is_none() => true,
            _ => return false,
        };

        let mut sub = self.inner(&pipeline);
        self.node(&mut sub, at, |plan| {
            plan.keep(rows, Keys::None, Order::default())
        });
        let mut set = Vec::new();
        let mut on = Vec::new();
        let mut per = Vec::new();
        for (i, (field, key)) in fields.iter().zip(&keys).enumerate() {
            let column = format!("$k{i}");
            let read = self.read(key, &sub.cols, at).0;
            set.push((column.clone(), read));
            let main = self.read(field, &flow.cols, at).0;
            on.push((main, self.at(Term::field(&column, None), at)));
            per.push(self.at(Term::field(&column, None), at));
        }
        let mut columns = Vec::new();
        for name in &include {
            let (read, numeric) = self.read(name, &sub.cols, at);
            let empty = self.at(Term::text(""), at);
            let value = self.at(Term::call("coalesce", vec![read, empty]), at);
            set.push((name.clone(), value));
            columns.push((name.clone(), numeric));
        }
        // A negated join is a `not` of the query: it is kept as one, over
        // whether the left join found a row.
        if negated.is_some() {
            let hit = self.at(Term::constant(Constant::Bool(true)), at);
            set.push(("$hit".to_owned(), hit));
        }
        self.node(&mut sub, at, |plan| plan.project(set, Vec::new()));
        let max = if negated.is_some() {
            Limit::stated(1)
        } else {
            max
        };
        self.node(&mut sub, at, |plan| {
            plan.keep(max, Keys::by(per, MissingKey::Drop), Order::default())
        });
        let left = left || negated.is_some();
        self.join_to(flow, at, sub.plan, left, on, !columns.is_empty());
        if let Some(written) = negated {
            self.none_found(flow, at, call.at, written);
        }
        for (name, numeric) in columns {
            flow.cols.set(&name, numeric);
        }
        true
    }

    /// The join of the rows with a subquery's, on its keys.
    fn join_to(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        right: Plan,
        left: bool,
        on: Vec<(Term, Term)>,
        adds: bool,
    ) {
        let kind = if left {
            JoinKind::Left
        } else {
            JoinKind::Inner
        };
        let missing = if left {
            Choice::open(
                &self.profile.unknown("join_missing_key"),
                MissingKey::Alone,
                MissingKey::Drop,
            )
        } else {
            MissingKey::Drop.into()
        };
        self.node(flow, at, |plan| {
            let node = Plan::join(kind, plan, right, Keys::by(on, missing));
            if adds { node.clash(Clash::Right) } else { node }
        });
    }

    /// `not` over whether a row was found: what `!join()` and `!match()` keep.
    fn none_found(&mut self, flow: &mut Flow, at: ByteSpan, call: ByteSpan, written: ByteSpan) {
        let hit = self.at(Term::field("$hit", None), call);
        let there = self.at(Predicate::present(hit), call);
        let settled = self.at(Predicate::settle(there), call);
        let not = self.at(Predicate::not(settled), written);
        self.node(flow, at, |plan| plan.filter(not));
    }

    /// The filters of a `{ ... }` that has nothing else.
    fn clause(
        &mut self,
        pipeline: &ast::Pipeline,
        flow: &Flow,
    ) -> Option<Vec<(Predicate, ByteSpan)>> {
        pipeline
            .steps()
            .map(|step| match step {
                ast::Step::Filter(filter) => {
                    let at = super::text::span(super::filter::unparen(filter.clone()).syntax());
                    let cond = self.condition(&filter, &flow.cols);
                    cond.extracts.is_empty().then_some((cond.test, at))
                }
                _ => None,
            })
            .collect()
    }

    /// `selfJoinFilter()`: the events whose key has, for each clause, an event
    /// that meets it.
    pub(super) fn self_join_filter(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let fields = self.listed(call, "field").filter(|f| !f.is_empty());
        let prefilter = call.flag(self.query, "prefilter", false);
        let pipelines: Option<Vec<ast::Pipeline>> =
            call.all("where").iter().map(subquery).collect();
        let (Some(fields), Some(prefilter), Some(pipelines), true) = (
            fields,
            prefilter,
            pipelines.filter(|p| !p.is_empty() && p.len() <= 16),
            call.only(&["field", "where", "prefilter"]),
        ) else {
            return self.box_call(call, flow, at);
        };
        let Some(clauses) = pipelines
            .iter()
            .map(|p| self.clause(p, flow))
            .collect::<Option<Vec<_>>>()
        else {
            return self.box_call(call, flow, at);
        };

        // Every clause reads the events as they are before this stage.
        let name = self.name("events");
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        flow.plan = self.s.plan(&name, input, true);
        flow.plan = self.at(std::mem::replace(&mut flow.plan, Plan::named("")), at);
        let mut any = Vec::new();
        let mut matching = Vec::new();
        for clause in clauses {
            let mut side = Flow::new(self.at(Plan::named(&name), at));
            let mut all = Vec::new();
            for (test, step) in clause {
                all.push(test.again());
                self.node(&mut side, step, |plan| plan.filter(test));
            }
            any.push(match all.len() {
                1 => all.remove(0),
                _ => self.at(Predicate::all(all), at),
            });
            let mut set = Vec::new();
            for (i, field) in fields.iter().enumerate() {
                let read = self.read(field, &flow.cols, at).0;
                set.push((format!("$k{i}"), read));
            }
            self.node(&mut side, at, |plan| plan.project(set, Vec::new()));
            matching.push(side.plan);
        }
        for side in matching {
            let mut on = Vec::new();
            for (i, field) in fields.iter().enumerate() {
                let main = self.read(field, &flow.cols, at).0;
                on.push((main, self.at(Term::field(&format!("$k{i}"), None), at)));
            }
            self.node(flow, at, |plan| {
                Plan::join(JoinKind::Semi, plan, side, Keys::by(on, MissingKey::Drop))
            });
        }
        if prefilter {
            let test = match any.len() {
                1 => any.remove(0),
                _ => self.at(Predicate::some_of(any), at),
            };
            self.node(flow, at, |plan| plan.filter(test));
        }
        let unknown = self.profile.unknown("false_positives");
        self.s.bound(
            "selfJoinFilter",
            Limit::any(&unknown, None),
            "selfJoinFilter() may pass events whose key has no matching event",
        );
    }

    /// `defineTable()`: a table a later `match()` reads.
    pub(super) fn define_table(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let name = call.literal(self.query, "name");
        let include = self.listed(call, "include").filter(|i| !i.is_empty());
        let pipeline = call.get("query").and_then(subquery);
        let (Some(name), Some(include), Some(pipeline), true) = (
            name,
            include,
            pipeline,
            call.only(&["query", "name", "include"]) && self.depth < DEPTH / 4,
        ) else {
            return self.box_call(call, flow, at);
        };
        let mut sub = self.inner(&pipeline);
        let set: Vec<(String, Term)> = include
            .iter()
            .map(|column| (column.clone(), self.read(column, &sub.cols, at).0))
            .collect();
        self.node(&mut sub, at, |plan| plan.project(set, Vec::new()));
        let table = Table {
            plan: Some(sub.plan),
            columns: include,
            at,
        };
        if let Some(old) = self.tables.insert(name, table) {
            self.unread(&old);
        }
    }

    /// A table nothing reads changes no alert.
    pub(super) fn unread(&mut self, table: &Table) {
        if table.plan.is_some() {
            self.s
                .leave_out(table.at, "no stage reads the table it defines");
        }
    }

    /// The rows of a table: one the query defines, or a lookup file.
    fn table_rows(&mut self, file: &str, columns: Vec<String>, at: ByteSpan) -> Option<Plan> {
        let name = format!("table::{file}");
        match self.tables.get_mut(file) {
            Some(table) => {
                if !columns.iter().all(|c| table.columns.contains(c)) {
                    return None;
                }
                if let Some(plan) = table.plan.take() {
                    self.s.plan(&name, plan, true);
                }
                Some(self.at(Plan::named(&name), at))
            }
            None => Some(self.at(Plan::reference(file, columns), at)),
        }
    }

    /// Whether a row of a table is the one for a key, in a `match()` mode.
    fn key_test(
        &self,
        param: &str,
        column: &str,
        mode: &str,
        ignore: bool,
        at: ByteSpan,
    ) -> Predicate {
        let given = self.at(Term::param(param), at);
        let held = self.at(Term::field(column, None), at);
        let test = match mode {
            "cidr" => Predicate::test(given, Op::Cidr, vec![held], Truth::False),
            "glob" => Predicate::test(
                given,
                Op::Glob(self.case(ignore, "ignore_case"), Wildcards::Star),
                vec![held],
                Truth::False,
            ),
            _ => {
                let case: Option<Choice<Case>> = ignore.then(|| self.case(true, "ignore_case"));
                Predicate::test(held, Op::Eq(case), vec![given], Truth::False)
            }
        };
        self.at(test, at)
    }

    /// `match()`, or `!match()`.
    pub(super) fn match_table(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
        negated: Option<ByteSpan>,
    ) {
        if !self.matched(call, flow, at, negated) {
            self.box_call(call, flow, at);
        }
    }

    fn matched(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
        written: Option<ByteSpan>,
    ) -> bool {
        let negated = written.is_some();
        if !call.only(&[
            "file",
            "field",
            "column",
            "include",
            "strict",
            "ignoreCase",
            "mode",
            "nrows",
        ]) {
            return false;
        }
        let (Some(file), Some(fields), Some(columns), Some(include), Some(strict), Some(ignore)) = (
            call.literal(self.query, "file"),
            self.listed(call, "field"),
            self.listed(call, "column"),
            self.listed(call, "include"),
            call.flag(self.query, "strict", true),
            call.flag(self.query, "ignoreCase", false),
        ) else {
            return false;
        };
        let columns = if columns.is_empty() {
            fields.clone()
        } else {
            columns
        };
        // Without `include` every column of the file is added, and which it
        // has is not in the query.
        if fields.is_empty()
            || fields.len() != columns.len()
            || (include.is_empty() && !negated)
            || (negated && !strict)
        {
            return false;
        }
        let mode = match call.get("mode") {
            None => "string".to_owned(),
            Some(mode) => match mode.literal(self.query) {
                Some(mode) => mode.to_ascii_lowercase(),
                None => return false,
            },
        };
        if !matches!(mode.as_str(), "string" | "glob" | "cidr") {
            return false;
        }
        let rows = match call.get("nrows") {
            None => Limit::by(From::Default, 1),
            Some(n) => match n.literal(self.query).and_then(|n| n.parse().ok()) {
                Some(n) => Limit::stated(n),
                None => return false,
            },
        };
        let mut needed = columns.clone();
        needed.extend(include.iter().filter(|c| !columns.contains(c)).cloned());
        let Some(table) = self.table_rows(&file, needed, at) else {
            return false;
        };

        let mut params = Vec::new();
        let mut tests = Vec::new();
        for (i, (field, column)) in fields.iter().zip(&columns).enumerate() {
            let param = format!("key{i}");
            params.push((param.clone(), self.read(field, &flow.cols, at).0));
            tests.push(self.key_test(&param, column, &mode, ignore, at));
        }
        let test = match tests.len() {
            1 => tests.remove(0),
            _ => self.at(Predicate::all(tests), at),
        };
        let mut found = Flow::new(table);
        self.node(&mut found, at, |plan| plan.filter(test));
        self.node(&mut found, at, |plan| {
            plan.keep(rows, Keys::None, Order::default())
        });
        let set: Vec<(String, Term)> = if negated {
            let hit = self.at(Term::constant(Constant::Bool(true)), at);
            vec![("$hit".to_owned(), hit)]
        } else {
            include
                .iter()
                .map(|c| (c.clone(), self.at(Term::field(c, None), at)))
                .collect()
        };
        self.node(&mut found, at, |plan| plan.project(set, Vec::new()));
        let inner = found.plan;
        self.node(flow, at, |plan| {
            plan.apply(params, inner, negated || !strict)
        });
        if let Some(written) = written {
            self.none_found(flow, at, call.at, written);
        } else {
            for name in &include {
                flow.cols.set(name, false);
            }
        }
        true
    }
}

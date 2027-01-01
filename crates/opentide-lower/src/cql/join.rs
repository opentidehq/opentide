//! `join()`, `selfJoinFilter()`, `match()` and `defineTable()`.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;
use vstd::prelude::*;

use crate::form::{
    Agg, Aggregate, Argument, Boxed, Choice, Constant, Duration, Frame, From, Keys, Limit, Op,
    Order, Plan, Predicate, Reach, Term, Why,
};
use crate::words::{
    Case, Clash, Depends, Dir, JoinKind, MissingKey, OnEmpty, OnFailure, Place, Repeats, Truth,
    Wildcards,
};

use crate::esql::value::stored;

use super::filter::text_test;
use super::names::Names;
use super::stats::Folds;
use super::texts::chosen_if;
use super::{Columns, DEPTH, Event, Flow, Lowerer, SOURCE, wide};
use opentide_cql::reading::{Arg, Call, Kind, Pipeline};

/// The rows of a subquery `join()` reads unless told.
const SUBQUERY_ROWS: u32 = 100_000;

/// The most that it may be told to read: "Minimum 1", "Maximum 200000".
const MOST_SUBQUERY_ROWS: u32 = 200_000;

/// The keys `selfJoin()` keeps unless told.
const KEYS: u32 = 20_000;

/// The most that it may be told to keep: "Minimum 1", "Variable default: 1,000,000".
const MOST_KEYS: u32 = 1_000_000;

/// The column of the number of a table's rows that an event's key has.
pub(super) const MATCHED: &str = "$matches";

/// The rows of a table one event can match with `nrows=max`.
const MATCHES: u32 = 500;

/// A table `defineTable()` made.
#[verus_verify]
pub(super) struct Table {
    /// Its plan, until something reads it.
    pub plan: Option<Plan>,
    /// `None` for a table of a call that is not lowered.
    pub columns: Option<Vec<String>>,
    pub at: ByteSpan,
}

/// Whether one of these is the name of a column that a module would keep under another
/// name: one with a `$` before it ([`stored`]). A stage that names the columns of a table
/// or of a match leaves such a query to the vendor.
// unproved(library): the standard library reads the first character.
pub(super) fn has_dollar<'a>(mut names: impl Iterator<Item = &'a String>) -> bool {
    names.any(|name| name.starts_with('$'))
}

/// The pipeline of a `{ ... }` argument.
fn subquery(arg: &Arg) -> Option<&Pipeline> {
    match arg.expr().map(|e| &e.is) {
        Some(Kind::Subquery(sub)) => sub.as_ref(),
        _ => None,
    }
}

/// The number of rows that a parameter asks for: from one, up to the most that its page
/// allows. No page says what another number does.
// unproved(parsing): the standard library reads the number.
fn count_up_to(text: &str, most: u32) -> Option<u32> {
    let rows = text.parse().ok()?;
    (1..=most).contains(&rows).then_some(rows)
}

impl Lowerer<'_> {
    /// The names written for a parameter.
    pub(super) fn listed(&self, call: &Call, parameter: &str) -> Option<Vec<String>> {
        call.all(parameter).iter().map(|a| a.literal()).collect()
    }

    /// The names in `include`, each once: a field asked for twice is one field.
    pub(super) fn included(&self, call: &Call) -> Option<Vec<String>> {
        let mut names: Vec<String> = Vec::new();
        for name in self.listed(call, "include")? {
            if !names.contains(&name) {
                names.push(name);
            }
        }
        Some(names)
    }

    /// The events a subquery reads: those of the time of the main query, or
    /// from `start` to `end`, each so long before the end of the main query.
    /// `None` for a time that is not a length.
    fn subquery_source(&self, call: &Call) -> Option<Plan> {
        let source = Plan::source(&[SOURCE.to_owned()]);
        if call.get("start").is_none() && call.get("end").is_none() {
            return Some(source);
        }
        let edge = |name: &str| {
            let Some(arg) = call.get(name) else {
                return Some(self.at(Term::edge(name == "start"), call.at));
            };
            let seconds = super::text::seconds(&arg.literal()?)?;
            let end = self.at(Term::edge(false), arg.at);
            let before = Term::constant(Constant::Duration(Duration::seconds(seconds)));
            let before = self.at(before, arg.at);
            Some(self.at(Term::call("subtract", vec![end, before]), arg.at))
        };
        Some(source.window_of(Reach::Between(edge("start")?, edge("end")?)))
    }

    /// A pipeline of its own over the events of a source.
    fn inner(&mut self, pipeline: &Pipeline, source: Plan) -> Flow {
        let source = self.at(source, pipeline.at);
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
            || !call.only(&[
                "query", "field", "key", "include", "mode", "max", "limit", "start", "end",
            ])
        {
            return false;
        }
        let Some(source) = self.subquery_source(call) else {
            return false;
        };
        let number = |parameter: &str, default: u32, most: u32| match call.get(parameter) {
            None => Some(Limit::by(From::Default, default)),
            Some(a) => count_up_to(&a.literal()?, most).map(Limit::stated),
        };
        let (Some(pipeline), Some(fields), Some(keys), Some(include), Some(max), Some(rows)) = (
            call.get("query").and_then(subquery),
            self.listed(call, "field"),
            self.listed(call, "key"),
            self.included(call),
            number("max", 1, u32::MAX),
            number("limit", SUBQUERY_ROWS, MOST_SUBQUERY_ROWS),
        ) else {
            return false;
        };
        let keys = if keys.is_empty() {
            fields.clone()
        } else {
            keys
        };
        // A negated join keeps the events that find nothing, so the columns of
        // `include` have no row to come from: the page's own example writes it,
        // and what it asks is disregarded.
        let include = if negated.is_some() {
            Vec::new()
        } else {
            include
        };
        if fields.is_empty() || fields.len() != keys.len() {
            return false;
        }
        let left = match call.literal("mode").as_deref() {
            None if call.get("mode").is_none() => false,
            Some("inner") => false,
            Some("left") if negated.is_none() => true,
            _ => return false,
        };

        let mut sub = self.inner(pipeline, source);
        self.node(&mut sub, at, |plan| {
            plan.keep(rows, Keys::None, Order::default())
        });
        let mut set = Vec::new();
        let mut on = Vec::new();
        let mut per = Vec::new();
        for (i, (field, key)) in fields.iter().zip(&keys).enumerate() {
            let column = format!("$k{i}");
            set.push((column.clone(), self.text_key(key, &sub.cols, at)));
            let main = self.text_key(field, &flow.cols, at);
            on.push((main, self.at(Term::field(&column, None), at)));
            per.push(self.at(Term::field(&column, None), at));
        }
        let mut columns = Vec::new();
        for name in &include {
            let (read, numeric) = self.read(name, &sub.cols, at);
            let empty = self.at(Term::text(""), at);
            let value = self.at(Term::call("coalesce", vec![read, empty]), at);
            set.push((stored(name), value));
            columns.push((name.clone(), numeric));
        }
        // A negated join is a `not` of the query: it is kept as one, over
        // whether the left join found a row.
        if negated.is_some() {
            let hit = self.at(Term::constant(Constant::Bool(true)), at);
            set.push(("$hit".to_owned(), hit));
        }
        self.closes(&sub.cols);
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
        // A left join gives every row of the main query.
        let missing = if left {
            MissingKey::Alone
        } else {
            MissingKey::Drop
        };
        self.node(flow, at, |plan| {
            let node = Plan::join(kind, plan, right, Keys::by(on, missing));
            if adds { node.clash(Clash::Right) } else { node }
        });
    }

    /// `not` over whether a row was found: what `!join()` and `!match()` keep.
    fn none_found(&mut self, flow: &mut Flow, at: ByteSpan, call: ByteSpan, written: ByteSpan) {
        let not = self.no_hit(call, written);
        self.node(flow, at, |plan| plan.filter(not));
    }

    /// `selfJoinFilter()`: the events whose key has, for each clause, an event
    /// that meets it. A negated one keeps the others.
    pub(super) fn self_join_filter(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
        negated: Option<ByteSpan>,
    ) {
        if !call.only(&["field", "where", "prefilter"])
            || !self.keys_filtered(call, flow, at, negated)
        {
            self.box_call(call, flow, at);
        }
    }

    /// `selfJoin()`: the events that `selfJoinFilter()` passes, grouped by the
    /// key with what `collect()` or `selectLast()` gives of the fields.
    pub(super) fn self_join(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if !self.self_joined(call, flow, at) {
            self.box_call(call, flow, at);
        }
    }

    fn self_joined(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let limit = match call.get("limit") {
            None => Some(Limit::by(From::Default, KEYS)),
            Some(limit) => limit
                .literal()
                .and_then(|n| count_up_to(&n, MOST_KEYS))
                .map(Limit::stated),
        };
        // No page says what the two of them give together, or neither.
        let fields = match (call.get("collect"), call.get("select")) {
            (Some(fields), None) => Some(("collect", fields)),
            (None, Some(fields)) => Some(("selectLast", fields)),
            _ => None,
        };
        let known = [
            "field",
            "where",
            "prefilter",
            "postfilter",
            "collect",
            "select",
            "limit",
        ];
        let (Some(limit), Some((name, fields)), Some(after), Some(keys), true) = (
            limit,
            fields,
            call.flag("postfilter", false),
            self.listed(call, "field"),
            call.only(&known),
        ) else {
            return false;
        };
        let mut aggregate = Call::bare(name, at);
        aggregate.args.push(("fields".to_owned(), fields.clone()));
        let mut folds = Folds::default();
        if self.fold_call(&aggregate, &flow.cols, &mut folds).is_none()
            || !self.keys_filtered(call, flow, at, None)
        {
            return false;
        }
        self.grouped(flow, at, keys, Some(limit), folds);
        if after {
            let wheres = call.all("where");
            for clause in wheres.iter().filter_map(subquery) {
                for (test, step) in self.filters(clause, &flow.cols).into_iter().flatten() {
                    self.node(flow, step, |plan| plan.filter(test));
                }
            }
        }
        true
    }

    /// Keeps the events whose key meets every `where`, or the others. Whether
    /// the clauses are ones that are lowered.
    fn keys_filtered(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
        negated: Option<ByteSpan>,
    ) -> bool {
        let wheres = call.all("where");
        let pipelines: Option<Vec<&Pipeline>> = wheres.iter().map(subquery).collect();
        let (Some(fields), Some(prefilter), Some(pipelines)) = (
            self.listed(call, "field").filter(|f| !f.is_empty()),
            call.flag("prefilter", false),
            pipelines.filter(|p| !p.is_empty() && p.len() <= 16),
        ) else {
            return false;
        };
        let Some(clauses) = pipelines
            .iter()
            .map(|p| self.filters(p, &flow.cols))
            .collect::<Option<Vec<_>>>()
        else {
            return false;
        };

        // Every clause reads the events as they are before this stage.
        let name = self.name("events");
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        flow.plan = self.s.plan(&name, input, true);
        flow.plan = self.at(std::mem::replace(&mut flow.plan, Plan::named("")), at);
        let mut any = Vec::new();
        let mut hits = Vec::new();
        for (c, clause) in clauses.into_iter().enumerate() {
            let mut side = Flow::new(self.at(Plan::named(&name), at));
            let mut all = Vec::new();
            for (test, step) in clause {
                all.push(test.again());
                self.node(&mut side, step, |plan| plan.filter(test));
                self.eased(&mut side);
            }
            any.push(match all.len() {
                1 => all.remove(0),
                _ => self.at(Predicate::all(all), at),
            });
            let mut set = Vec::new();
            let mut on = Vec::new();
            for (i, field) in fields.iter().enumerate() {
                let read = self.key(field, &flow.cols, at);
                set.push((format!("$k{i}"), read.again()));
                on.push((read, self.at(Term::field(&format!("$k{i}"), None), at)));
            }
            if negated.is_none() {
                self.node(&mut side, at, |plan| plan.project(set, Vec::new()));
                self.node(flow, at, |plan| {
                    let keys = Keys::by(on, MissingKey::Drop);
                    Plan::join(JoinKind::Semi, plan, side.plan, keys)
                });
                continue;
            }
            // Which clauses the key of an event meets, for the `not` over it.
            let hit = format!("$hit{c}");
            let yes = self.at(Term::constant(Constant::Bool(true)), at);
            let pairs = Keys::by(set, MissingKey::Drop);
            self.node(&mut side, at, |plan| {
                plan.group(pairs, Vec::new(), OnEmpty::None)
            });
            let keys = (0..fields.len()).map(|i| format!("$k{i}")).collect();
            self.node(&mut side, at, |plan| {
                plan.project(vec![(hit.clone(), yes)], keys)
            });
            self.join_to(flow, at, side.plan, true, on, false);
            let hit = self.at(Term::field(&hit, None), call.at);
            hits.push(self.at(Predicate::present(hit), call.at));
        }
        let test = match any.len() {
            1 => any.remove(0),
            _ => self.at(Predicate::some_of(any), at),
        };
        if let Some(written) = negated {
            if prefilter {
                hits.push(test);
            }
            let all = match hits.len() {
                1 => hits.remove(0),
                _ => self.at(Predicate::all(hits), call.at),
            };
            let settled = self.at(Predicate::settle(all), call.at);
            let not = self.at(Predicate::not(settled), written);
            self.node(flow, at, |plan| plan.filter(not));
        } else if prefilter {
            self.node(flow, at, |plan| plan.filter(test));
        }
        let unknown = self.profile.unknown("false_positives");
        self.s.bound(
            "selfJoinFilter",
            Limit::any(&unknown, None),
            "selfJoin() and selfJoinFilter() may take a key without a matching event for one that has it",
        );
        true
    }

    /// `defineTable()` with a window of its own: a table a later `match()` reads.
    pub(super) fn define_table(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let name = call.literal("name");
        let include = self
            .included(call)
            .filter(|i| !i.is_empty() && !has_dollar(i.iter()));
        let pipeline = call.get("query").and_then(subquery);
        let whole = include.iter().flatten().any(|column| column == "*");
        let (Some(name), Some(include), Some(pipeline), Some(source), true) = (
            name,
            include,
            pipeline,
            self.subquery_source(call),
            call.only(&["query", "name", "include", "start", "end"])
                && !whole
                && self.depth < DEPTH / 4,
        ) else {
            self.shadow_table(call, at);
            return self.box_call(call, flow, at);
        };
        let mut sub = self.inner(pipeline, source);
        let set: Vec<(String, Term)> = include
            .iter()
            .map(|column| (column.clone(), self.read(column, &sub.cols, at).0))
            .collect();
        self.closes(&sub.cols);
        self.node(&mut sub, at, |plan| plan.project(set, Vec::new()));
        let table = Table {
            plan: Some(sub.plan),
            columns: Some(include),
            at: self.s.place(at),
        };
        if let Some(old) = self.tables.insert(name, table) {
            self.unread(&old);
        }
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// A table nothing reads changes no alert.
    #[verus_spec(
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
    )]
    pub(super) fn unread(&mut self, table: &Table) {
        if table.plan.is_some() {
            self.s
                .leave_out(table.at, "no stage reads the table it defines");
        }
    }
}

impl Lowerer<'_> {
    /// The rows of a table: one the query defines, or a lookup file.
    pub(super) fn table_rows(
        &mut self,
        file: &str,
        columns: Vec<String>,
        at: ByteSpan,
    ) -> Option<Plan> {
        let name = format!("table::{file}");
        match self.tables.get_mut(file) {
            Some(table) => {
                let held = table.columns.as_ref()?;
                if !columns.iter().all(|c| held.contains(c)) {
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

    /// The columns of a table that a stage takes all of: those of the query's
    /// own table, or those of a file that the query reads.
    pub(super) fn all_columns(&self, file: &str, stage: ByteSpan) -> Option<(Vec<String>, bool)> {
        match self.tables.get(file) {
            Some(table) => Some((table.columns.clone()?, true)),
            None => Some((self.file_columns(self.stage_key(stage))?, false)),
        }
    }

    /// `readFile()`: the rows of files and tables, one after another, and
    /// nothing of what came before.
    pub(super) fn read_file(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if !self.files_read(call, flow, at) {
            self.box_call(call, flow, at);
        }
    }

    fn files_read(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let rows = match call.get("limit") {
            None => Some(None),
            Some(n) => n
                .literal()
                .and_then(|n| count_up_to(&n, u32::MAX))
                .map(|n| Some(Limit::stated(n))),
        };
        let (Some(files), Some(include), Some(rows), true) = (
            self.listed(call, "file").filter(|f| !f.is_empty()),
            self.included(call),
            rows,
            call.only(&["file", "include", "limit"]) && self.only_source(flow),
        ) else {
            return false;
        };
        let mut plans = Vec::new();
        let mut made = Names::new();
        let mut open = false;
        for file in files {
            let (all, known) = match (self.tables.get(&file), include.is_empty()) {
                (None, false) => (include.clone(), true),
                (Some(table), false) => {
                    let Some(held) = &table.columns else {
                        return false;
                    };
                    let asked = include.iter().filter(|c| held.contains(c));
                    (asked.cloned().collect(), true)
                }
                (_, true) => match self.all_columns(&file, at) {
                    Some(columns) => columns,
                    None => return false,
                },
            };
            if has_dollar(all.iter()) {
                return false;
            }
            made.extend(&all);
            open |= !known;
            let Some(plan) = self.table_rows(&file, all, at) else {
                return false;
            };
            plans.push(plan);
        }
        flow.plan = match plans.len() {
            1 => plans.remove(0),
            _ => self.at(Plan::union(plans), at),
        };
        if !include.is_empty() {
            self.node(flow, at, |plan| plan.project(Vec::new(), include));
        }
        if let Some(rows) = rows {
            self.node(flow, at, |plan| {
                plan.keep(rows, Keys::None, Order::default())
            });
        }
        flow.cols = Columns {
            made,
            changed: true,
            no_time: true,
            event: Event::Lost,
            ..Columns::default()
        };
        if open {
            wide::open(&mut flow.cols.open, self.stage_key(at), Names::new());
        }
        true
    }

    /// Whether a row of a table is the one for a key, in a `match()` mode.
    pub(super) fn key_test(
        &self,
        param: &str,
        column: &str,
        mode: &str,
        ignore: bool,
        at: ByteSpan,
    ) -> Predicate {
        // The usual form, which is proved against what the pages say of it.
        if !matches!(mode, "cidr" | "glob") && !ignore {
            return self.exact_key(param, column, at);
        }
        let given = self.at(Term::param(param), at);
        let held = self.at(Term::field(column, None), at);
        let test = match mode {
            "cidr" => Predicate::test(given, Op::Cidr, vec![held], Truth::False),
            "glob" => text_test(
                given,
                Op::Glob(self.case(ignore, "ignore_case"), Wildcards::Star),
                vec![held],
                Truth::False,
            ),
            // The exact mode that ignores the letter case.
            _ => {
                let case: Option<Choice<Case>> = Some(self.case(true, "ignore_case"));
                text_test(held, Op::Eq(case), vec![given], Truth::False)
            }
        };
        self.at(test, at)
    }

    /// Which matching rows come first: the most specific subnet, the first
    /// pattern in lexicographical order. In a file the last row does, but the
    /// rows of a reference table have no place.
    fn match_order(&self, mode: &str, columns: &[String], at: ByteSpan) -> Order {
        let Some(column) = columns.first() else {
            return Order::default();
        };
        let held = self.at(Term::field(column, None), at);
        match mode {
            "cidr" => {
                let slash = self.at(Term::text("/"), at);
                let parts = self.at(Term::call("split", vec![held, slash]), at);
                let second = self.at(Term::constant(Constant::Int(1)), at);
                let bits = self.at(Term::call("get", vec![parts, second]), at);
                let bits = Term::call("cast", vec![bits]).with("to", "int");
                let bits = self.at(bits, at);
                Order(vec![(bits, Dir::Desc.into(), Place::First.into())])
            }
            "glob" => Order(vec![(held, Dir::Asc.into(), Place::Last.into())]),
            _ => Order::default(),
        }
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

    /// The mode of a `match()`, how many rows an event can match, and that number.
    fn match_rows(&self, call: &Call) -> Option<(String, Limit<u32>, u32)> {
        let mode = match call.get("mode") {
            None => "string".to_owned(),
            Some(mode) => mode.literal()?.to_ascii_lowercase(),
        };
        let (rows, most) = match call.get("nrows") {
            None => (Limit::by(From::Default, 1), 1),
            Some(n) => {
                let most = match n.literal()?.as_str() {
                    "max" => MATCHES,
                    n => count_up_to(n, MATCHES)?,
                };
                (Limit::stated(most), most)
            }
        };
        let known = matches!(mode.as_str(), "string" | "glob" | "cidr");
        known.then_some((mode, rows, most))
    }

    /// The fields of a `match()` as parameters, and the test of the columns against them.
    fn keys_tested(
        &mut self,
        pairs: &[(&String, &String)],
        cols: &Columns,
        mode: &str,
        ignore: bool,
        at: ByteSpan,
    ) -> (Vec<(String, Term)>, Predicate) {
        let mut params = Vec::new();
        let mut tests = Vec::new();
        for (i, (field, column)) in pairs.iter().enumerate() {
            let param = format!("key{i}");
            params.push((param.clone(), self.read(field, cols, at).0));
            tests.push(self.key_test(&param, column, mode, ignore, at));
        }
        let test = match tests.len() {
            1 => tests.remove(0),
            _ => self.at(Predicate::all(tests), at),
        };
        (params, test)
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
            call.literal("file"),
            self.listed(call, "field"),
            self.listed(call, "column"),
            self.included(call),
            call.flag("strict", true),
            call.flag("ignoreCase", false),
        ) else {
            return false;
        };
        let columns = if columns.is_empty() {
            fields.clone()
        } else {
            columns
        };
        let unnamed = [&fields, &columns, &include]
            .into_iter()
            .flatten()
            .chain([&file])
            .any(String::is_empty);
        if unnamed || fields.is_empty() || fields.len() != columns.len() || (negated && !strict) {
            return false;
        }
        let Some((mode, rows, most)) = self.match_rows(call) else {
            return false;
        };
        // Without `include` every column but those of the key is added.
        let mut open = false;
        let mut include = include;
        // An `include` that is written and empty asks for no column.
        if include.is_empty() && !negated && call.get("include").is_none() {
            let Some((all, known)) = self.all_columns(&file, at) else {
                return false;
            };
            include = all.into_iter().filter(|c| !columns.contains(c)).collect();
            // The event's own time and identity are not read by these names.
            if include.iter().any(|c| c.starts_with('@')) {
                return false;
            }
            open = !known;
        }
        if has_dollar(columns.iter().chain(&include)) {
            return false;
        }
        let mut needed = columns.clone();
        needed.extend(include.iter().filter(|c| !columns.contains(c)).cloned());
        let Some(table) = self.table_rows(&file, needed, at) else {
            return false;
        };

        let pairs: Vec<(&String, &String)> = fields.iter().zip(&columns).collect();
        let (params, test) = self.keys_tested(&pairs, &flow.cols, &mode, ignore, at);
        // "The last matching row in the file" is used of exact matches, and the
        // rows of a table have no place. So where a key has more rows than are
        // taken, the columns they give are the box's.
        let counted = !negated && mode == "string" && !include.is_empty();
        let mut found = Flow::new(table);
        self.node(&mut found, at, |plan| plan.filter(test));
        if counted {
            self.count_matched(&mut found, at);
        }
        let order = self.match_order(&mode, &columns, at);
        self.node(&mut found, at, |plan| plan.keep(rows, Keys::None, order));
        let set = self.matched_columns(&include, negated, counted, at);
        self.node(&mut found, at, |plan| plan.project(set, Vec::new()));
        let inner = found.plan;
        self.node(flow, at, |plan| {
            plan.apply(params, inner, negated || !strict)
        });
        if let Some(written) = written {
            self.none_found(flow, at, call.at, written);
        } else {
            if counted {
                self.one_row_or_box(call, flow, &fields, &include, most, at);
            }
            for name in &include {
                flow.cols.set(name, false);
            }
            if open {
                wide::open(
                    &mut flow.cols.open,
                    self.stage_key(at),
                    Names::of_all(&columns),
                );
            }
        }
        true
    }

    /// The number of the rows found, on each of them.
    pub(super) fn count_matched(&self, found: &mut Flow, at: ByteSpan) {
        let rows_of_key = self.at(Aggregate::new(MATCHED, Agg::Rows), at);
        self.node(found, at, |plan| {
            plan.window(Keys::None, Order::default(), Frame::All, vec![rows_of_key])
        });
    }

    /// What a row of the table gives the event: its columns, under names of
    /// their own where the number of the key's rows decides what they are.
    fn matched_columns(
        &self,
        include: &[String],
        negated: bool,
        counted: bool,
        at: ByteSpan,
    ) -> Vec<(String, Term)> {
        if negated {
            let hit = self.at(Term::constant(Constant::Bool(true)), at);
            return vec![("$hit".to_owned(), hit)];
        }
        let mut set = Vec::new();
        for (i, column) in include.iter().enumerate() {
            let name = if counted {
                format!("$m{i}")
            } else {
                column.clone()
            };
            set.push((name, self.at(Term::field(column, None), at)));
        }
        if counted {
            set.push((MATCHED.to_owned(), self.at(Term::field(MATCHED, None), at)));
        }
        set
    }

    /// Each column `match()` adds: the row's, unless its key has more rows than
    /// `most`, where LogScale is asked which the event gets. An event without a
    /// row, and a row without the column, keep what the event had.
    fn one_row_or_box(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        fields: &[String],
        include: &[String],
        most: u32,
        at: ByteSpan,
    ) {
        let mut set = Vec::new();
        let mut held = vec![MATCHED.to_owned()];
        for (i, column) in include.iter().enumerate() {
            let column = column.clone();
            let row = format!("$m{i}");
            let asked = self.asked_row(call, flow, &column, fields, most == 1, at);
            let more = self.more_rows(most, at);
            let value = self.at(Term::field(&row, None), at);
            let there = self.at(Predicate::present(value), at);
            let value = self.at(Term::field(&row, None), at);
            let old = self.at(Term::field(&column, None), at);
            let value = self.at(chosen_if(there, value, old), at);
            set.push((column, self.at(chosen_if(more, asked, value), at)));
            held.push(row);
        }
        self.node(flow, at, |plan| plan.map(set).without(held));
    }

    /// Whether the event's key has more rows than `most`.
    pub(super) fn more_rows(&self, most: u32, at: ByteSpan) -> Predicate {
        let count = self.at(Term::field(MATCHED, None), at);
        let limit = self.whole(i64::from(most), at);
        self.holds(count, Op::Gt, limit, at)
    }

    /// What LogScale answers for one name a match adds, where the key has more
    /// rows than are taken. The answer depends on the call, the name and the
    /// event's keys, and on nothing else that the event holds.
    pub(super) fn asked_row(
        &mut self,
        call: &Call,
        flow: &Flow,
        name: &str,
        fields: &[String],
        same: bool,
        at: ByteSpan,
    ) -> Term {
        let text = self
            .query
            .get(call.at.start..call.at.end)
            .unwrap_or_default();
        let text = self.at(Term::text(text), at);
        let named = self.at(Term::text(name), at);
        let mut args = vec![Argument::Of(text), Argument::Of(named)];
        for field in fields {
            args.push(Argument::Of(self.read(field, &flow.cols, at).0));
        }
        let mut of = Boxed::new("match row", Why::Unsupported, args);
        of.reads = Some(Depends::Args);
        // Where several rows are taken, the events they make hold the same
        // keys and each gets its own row, so the answers may differ.
        of.same_answer = same.then_some(Repeats::Always);
        of.on_failure = Some(OnFailure::Missing);
        self.at(Term::boxed(of), call.at)
    }
}

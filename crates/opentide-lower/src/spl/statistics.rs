//! The commands that count: `stats`, `eventstats`, `streamstats`, `top`,
//! `tstats` and `bin`.
//!
//! Verus: out of scope (rule 4): it reads a `rowan` tree; `crate::seal` checks what it
//! makes

use std::collections::BTreeMap;

use opentide_spl::SyntaxKind as K;
use opentide_spl::SyntaxNode as Node;

use super::aggregates::Aggregates;
use super::stages::{arguments, put};
use super::table::{Column, Kind, Running, Table, number, own, whole};
use super::tree::{self, child, flag, nodes, options, text, value};
use super::{Lowering, plan, time};
use crate::form::{
    Agg, Aggregate, Boxed, Choice, Constant, Frame, From as Who, Keys, Limit, Plan, Predicate,
    Term, Why, int,
};
use crate::words::{DropKeep, ListKey, Maps, MissingKey, OnEmpty, Repeats};

/// The items of a stats command, in order.
fn items(of: &Node) -> Vec<Node> {
    of.children()
        .filter(|n| matches!(n.kind(), K::AGGREGATE_ITEM | K::MACRO_CALL))
        .collect()
}

/// The names after `by`, `None` where one is no name.
fn by(of: &Node) -> Option<Vec<String>> {
    let Some(clause) = child(of, K::BY_CLAUSE) else {
        return Some(Vec::new());
    };
    let mut names: Vec<String> = Vec::new();
    for part in clause.children() {
        match part.kind() {
            K::IDENTIFIER | K::STR => {
                let name = tree::name(&part);
                if !names.contains(&name) {
                    names.push(name);
                }
            }
            K::COMMAND_OPTION => {}
            _ => return None,
        }
    }
    Some(names)
}

/// A value as a key. Splunk compares keys as texts: a column of one type is
/// compared so already.
fn key(of: &super::expression::Val) -> Term {
    of.term.again()
}

/// The rows of a stats command by its keys, as texts.
fn sorted(keys: &[String], columns: &BTreeMap<String, Column>) -> Running {
    Running::By(
        keys.iter()
            .map(|name| {
                let of = Term::field(&own(name), None);
                let number = columns.get(name).is_some_and(|c| c.kind == Kind::Num);
                let of = if number {
                    Term::call("cast", vec![of]).with("to", "string")
                } else {
                    of
                };
                (of, false)
            })
            .collect(),
    )
}

/// The rows with what the aggregates are computed into.
fn finished(plan: Plan, made: Aggregates) -> Plan {
    if made.hidden().is_empty() {
        return plan;
    }
    let drop = made.hidden().iter().map(|n| crate::form::text(n)).collect();
    let set = made
        .after
        .into_iter()
        .map(|(name, term)| (own(&name), term))
        .collect();
    plan.map(set).with("drop", crate::form::list(drop))
}

impl Lowering<'_> {
    /// The keys of a group: each value of a field that has several is one.
    fn keys(&self, names: &[String], table: &Table) -> Keys<(String, Term)> {
        let mut lists = false;
        let all: Vec<(String, Term)> = names
            .iter()
            .map(|name| {
                let of = self.field(name, table);
                lists |= of.list;
                (own(name), key(&of))
            })
            .collect();
        if all.is_empty() {
            return Keys::None;
        }
        Keys::By(
            all,
            Choice::of(MissingKey::Drop),
            lists.then(|| Choice::of(ListKey::Each)),
        )
    }

    /// A list that `eval` made may have a value twice, and `stats` then counts
    /// its row twice: such a key is spread out first.
    fn spread(names: &[String], table: Table) -> Table {
        names.iter().fold(table, |table, name| {
            let column = table.column(name);
            if !(column.list && column.evaluated && table.columns.contains_key(name)) {
                return table;
            }
            let field = own(name);
            let mut table = table.with(|plan| {
                let columns = vec![(field.clone(), field)];
                plan.expand(columns, DropKeep::Drop, DropKeep::Drop, Maps::One)
            });
            table.set(
                name,
                Column {
                    list: false,
                    ..column
                },
            );
            table
        })
    }

    fn grouped(&mut self, names: &[String], made: Aggregates, table: Table) -> Table {
        let table = Self::spread(names, table);
        let mut columns = BTreeMap::new();
        for name in names {
            let of = table.column(name);
            columns.insert(name.clone(), Column { list: false, ..of });
        }
        columns.extend(made.columns.iter().cloned());
        // With nothing to read, a count still has a row, and another function
        // has not.
        let counts = made.all.iter().any(|a| {
            matches!(
                crate::form::under(a.draft(), "agg").map(|j| &j.kind),
                Some(opentide_mir::Kind::Str(agg)) if agg == "count" || agg == "distinct"
            )
        });
        let empty = if counts { OnEmpty::Row } else { OnEmpty::None };
        let keys = self.keys(names, &table);
        let mut made = made;
        let aggs = std::mem::take(&mut made.all);
        let aggs = aggs.into_iter().map(named).collect();
        let plan = finished(table.plan.group(keys, aggs, empty), made);
        let order = sorted(names, &columns);
        Table::of(plan, columns, order)
    }

    pub(super) fn stats(&mut self, of: &Node, table: Table) -> Result<Table, Table> {
        let name = tree::command(of);
        let (Some(mut names), None) = (by(of), child(of, K::CHART_WHERE)) else {
            return Err(table);
        };
        if name == "chart" {
            // One field makes the rows; a second one makes columns.
            let over: Vec<Node> = child(of, K::OVER_CLAUSE)
                .map(|o| nodes(&o))
                .unwrap_or_default();
            match over.as_slice() {
                [] => {}
                [one] if one.kind() == K::IDENTIFIER => names.insert(0, tree::name(one)),
                _ => return Err(table),
            }
            if names.len() != 1 {
                return Err(table);
            }
        }
        if options(of).iter().any(|(name, option)| {
            matches!(name.as_str(), "allnum" | "dedup_splitvals") && flag(option) != Some(false)
        }) {
            return Err(table);
        }
        let Some(made) = self.aggregates(&items(of), &table) else {
            return Err(table);
        };
        let mut after = self.grouped(&names, made, table);
        if name == "chart" {
            after.order = Running::Unknown;
        }
        Ok(after)
    }

    pub(super) fn eventstats(&mut self, of: &Node, table: Table) -> Result<Table, Table> {
        let Some(names) = by(of) else {
            return Err(table);
        };
        if options(of).iter().any(|(_, o)| flag(o) != Some(false)) {
            return Err(table);
        }
        let Some(made) = self.aggregates(&items(of), &table) else {
            return Err(table);
        };
        Ok(self.windowed(&names, Frame::All, made, table))
    }

    /// Aggregates beside each row. A row without a key has none.
    fn windowed(
        &mut self,
        names: &[String],
        frame: Frame,
        made: Aggregates,
        table: Table,
    ) -> Table {
        let keys: Vec<Term> = names
            .iter()
            .map(|name| key(&self.field(name, &table)))
            .collect();
        let order = match frame {
            Frame::All => super::search::any_order(),
            Frame::Rows(..) => table.running(self.session.profile),
        };
        let mut made = made;
        let mut table = table;
        for (name, column) in &made.columns {
            table.set(name, *column);
        }
        let aggs = std::mem::take(&mut made.all)
            .into_iter()
            .map(named)
            .collect();
        table.with(|plan| {
            finished(
                plan.window(Keys::by(keys, MissingKey::Alone), order, frame, aggs),
                made,
            )
        })
    }

    pub(super) fn streamstats(&mut self, of: &Node, table: Table) -> Result<Table, Table> {
        let Some(names) = by(of) else {
            return Err(table);
        };
        let mut current = true;
        let mut global = true;
        let mut rows = 0_i64;
        for (name, option) in options(of) {
            match (name.as_str(), flag(&option)) {
                ("current", Some(says)) => current = says,
                ("global", Some(says)) => global = says,
                ("allnum", Some(false)) => {}
                ("window", _) => match value(&option).parse::<i64>() {
                    Ok(n @ 0..=1_000_000) => rows = n,
                    _ => return Err(table),
                },
                _ => return Err(table),
            }
        }
        if rows > 0 && global && !names.is_empty() {
            // The last rows of all, and among those the ones of the group: two
            // frames in one.
            return Err(table);
        }
        let Some(made) = self.aggregates(&items(of), &table) else {
            return Err(table);
        };
        let last = if current { 0 } else { -1 };
        let from = (rows > 0).then(|| last - rows + 1);
        Ok(self.windowed(&names, Frame::Rows(from, Some(last)), made, table))
    }

    /// `top` and `rare`: the values that are there most, or least.
    #[expect(
        clippy::too_many_lines,
        reason = "the options, the counts and their columns"
    )]
    pub(super) fn top(&mut self, top: bool, of: &Node, table: Table) -> Result<Table, Table> {
        let mut limit = Some(Limit::by(Who::Default, 10));
        let mut count = "count".to_owned();
        let mut percent = "percent".to_owned();
        let mut show = (true, true);
        for (name, option) in options(of) {
            match (name.as_str(), flag(&option)) {
                ("limit", _) => match value(&option).parse::<u32>() {
                    Ok(0) => limit = None,
                    Ok(n) => limit = Some(Limit::stated(n)),
                    Err(_) => return Err(table),
                },
                ("countfield", _) => count = value(&option),
                ("percentfield", _) => percent = value(&option),
                ("showcount", Some(says)) => show.0 = says,
                ("showperc", Some(says)) => show.1 = says,
                ("useother", Some(false)) => {}
                _ => return Err(table),
            }
        }
        let mut names = Vec::new();
        let mut split = None;
        for part in arguments(of) {
            match part.kind() {
                K::NUMBER if names.is_empty() => match text(&part).parse::<u32>() {
                    Ok(n @ 1..) => limit = Some(Limit::stated(n)),
                    _ => return Err(table),
                },
                K::IDENTIFIER if tree::word(&part) == "by" && split.is_none() => {
                    split = Some(names.len());
                }
                K::IDENTIFIER | K::STR => names.push(tree::name(&part)),
                _ => return Err(table),
            }
        }
        let split = split.unwrap_or(names.len());
        if split == 0 || names.contains(&count) || names.contains(&percent) {
            return Err(table);
        }
        let per: Vec<String> = names.split_off(split);
        let mut columns = BTreeMap::new();
        for name in names.iter().chain(&per) {
            let of = table.column(name);
            columns.insert(name.clone(), Column { list: false, ..of });
        }
        let keys: Vec<String> = per.iter().chain(&names).cloned().collect();
        let read = |name: &String| Term::field(&own(name), None);
        let hits = || Term::field("$count", None);
        // What a percentage is of are the rows that have every field, however many
        // values they have.
        let there = names
            .iter()
            .map(|n| Predicate::present(self.field(n, &table).plain()));
        let there = there.collect();
        let whole_of = per.iter().map(|n| self.field(n, &table).plain()).collect();
        let plan = table.plan.window(
            Keys::by(whole_of, MissingKey::Alone),
            super::search::any_order(),
            Frame::All,
            vec![Aggregate::new("$all", Agg::Rows).only(Predicate::all(there))],
        );
        let table = Self::spread(&keys, Table { plan, ..table });
        let keys = self.keys(&keys, &table);
        let plan = table.plan.group(
            keys,
            vec![
                Aggregate::new("$count", Agg::Rows),
                Aggregate::new("$all", Agg::Max(Term::field("$all", None))),
            ],
            OnEmpty::None,
        );
        // The greatest value is first among those as frequent.
        let mut order = vec![(hits(), top)];
        order.extend(names.iter().map(|n| (read(n), true)));
        let running = super::table::ordered(order.into_iter());
        let plan = match limit {
            Some(limit) => plan.keep(
                limit,
                Keys::by(per.iter().map(read).collect(), MissingKey::Same),
                running,
            ),
            None => plan,
        };
        let mut set = Vec::new();
        if show.0 {
            set.push((own(&count), hits()));
            columns.insert(count, Column::one(Kind::Num));
        }
        if show.1 {
            let part = Term::call(
                "divide",
                vec![
                    Term::call("multiply", vec![hits(), whole(100)]),
                    Term::field("$all", None),
                ],
            )
            .with("result", "real");
            let part = Term::call("round", vec![part])
                .with("digits", int(6))
                .with("half", "up");
            set.push((own(&percent), part));
            columns.insert(percent, Column::one(Kind::Num));
        }
        let drop = crate::form::list(vec![crate::form::text("$count"), crate::form::text("$all")]);
        let plan = plan.map(set).with("drop", drop);
        Ok(Table::of(plan, columns, Running::Unknown))
    }

    /// `tstats`: a `stats` over a data model, or over what the index holds of
    /// each event.
    pub(super) fn tstats(&mut self, of: &Node, table: Table) -> Result<Table, Table> {
        let Some(names) = by(of) else {
            return Err(table);
        };
        // A macro among the options may be any of them.
        if of.children().any(|n| n.kind() == K::MACRO_CALL) {
            return Err(table);
        }
        let mut summaries = false;
        let mut fill = None;
        let mut span = None;
        for (name, option) in options(of) {
            match (name.as_str(), flag(&option)) {
                ("summariesonly", Some(says)) => summaries = says,
                ("fillnull_value", _) => fill = Some(value(&option)),
                ("span", _) => span = Some(value(&option)),
                ("prestats" | "append", Some(false))
                | ("allow_old_summaries" | "local" | "include_reduced_buckets", Some(_))
                | ("chunk_size", _) => {}
                _ => return Err(table),
            }
        }
        let model = of
            .children_with_tokens()
            .skip_while(|e| e.kind() != K::FROM_KW)
            .find_map(|e| e.into_node())
            .filter(|n| matches!(n.kind(), K::IDENTIFIER | K::STR))
            .map(|n| tree::name(&n));
        if model.is_some() != tree::has(of, K::DATAMODEL_KW)
            || model.is_none() && tree::has(of, K::FROM_KW)
        {
            // `from sid=` and namespaces.
            return Err(table);
        }
        let source = model.unwrap_or_else(|| "events".to_owned());
        let mut events = Table::events(plan(&[source]));
        let terms = child(of, K::SEARCH_EXPRESSION);
        let (test, times) = match &terms {
            Some(terms) => self.searched(terms, &events, true),
            None => (None, Vec::new()),
        };
        events.plan = self.window(events.plan, &times);
        if summaries {
            // What is summarised lags behind what is indexed, by nobody's rule.
            let args = vec![crate::form::Argument::Row];
            let mut summarised = Boxed::new("summariesonly", Why::Closed, args);
            summarised.same_answer = Some(Repeats::Run);
            let test = self.unsure(summarised);
            events = events.with(|plan| plan.filter(test));
        }
        if let Some(test) = test {
            events = events.with(|plan| plan.filter(test));
        }
        if let Some(fill) = fill {
            for name in &names {
                if name != "_time" {
                    let of = self.field(name, &events).plain();
                    let of = Term::call("coalesce", vec![of, Term::text(&fill)]);
                    events = put(events, name, of, Column::TEXT);
                }
            }
        }
        // An aggregate of `_time` reads the time itself, not the span it is in.
        let Some(made) = self.aggregates(&items(of), &events) else {
            return Err(table);
        };
        if names.iter().any(|n| n == "_time") {
            let Some(cut) = span
                .as_deref()
                .and_then(|s| self.cut(Term::field("$time", None), s))
            else {
                // Without a span Splunk takes one from the window's length.
                return Err(table);
            };
            events = put(events, "_time", cut, Column::one(Kind::Time));
        } else if span.is_some() {
            return Err(table);
        }
        Ok(self.grouped(&names, made, events))
    }

    /// The start of the span a time is in.
    fn cut(&self, of: Term, span: &str) -> Option<Term> {
        let (width, days) = time::span(span)?;
        if !days {
            return Some(Term::call("bin", vec![of]).with("width", width));
        }
        // Days begin where the user is.
        (width == crate::form::Duration::seconds(86_400)).then(|| self.day(of, "%Y-%m-%d"))
    }

    pub(super) fn bin(&mut self, of: &Node, table: Table) -> Result<Table, Table> {
        let options = options(of);
        let [(name, span)] = options.as_slice() else {
            return Err(table);
        };
        let parts = arguments(of);
        let (field, into) = match parts.as_slice() {
            [field] => (field, field),
            [field, word, into] if tree::word(word) == "as" => (field, into),
            _ => return Err(table),
        };
        if name != "span" {
            return Err(table);
        }
        let (field, into) = (tree::name(field), tree::name(into));
        let span = value(span);
        let read = self.field(&field, &table);
        if read.kind == Kind::Time {
            let Some(cut) = self.cut(read.term, &span) else {
                return Err(table);
            };
            return Ok(put(table, &into, cut, Column::one(Kind::Time)));
        }
        // A number becomes the text `10-20`; a text and a list stay.
        let (Kind::Num | Kind::Text, Ok(width @ 1..)) = (read.kind, span.parse::<i64>()) else {
            return Err(table);
        };
        let of = read.plain();
        let list = table.column(&field).list;
        let low = Term::call("bin", vec![number(of.again())]).with("width", int(width));
        let low = Term::call("cast", vec![low]).with("to", "int");
        let high = Term::call("add", vec![low.again(), whole(width)]);
        let dash = Term::constant(Constant::Text("-".into()));
        let made = Term::call("concat", vec![low, dash, high]);
        let of = Term::call("coalesce", vec![made, of]);
        Ok(put(
            table,
            &into,
            of,
            Column {
                list,
                ..Column::one(Kind::Str)
            },
        ))
    }
}

/// An aggregate's name as the module writes it.
fn named(of: Aggregate) -> Aggregate {
    let name = match crate::form::under(of.draft(), "name").map(|j| &j.kind) {
        Some(opentide_mir::Kind::Str(name)) if name.starts_with("$a") => return of,
        Some(opentide_mir::Kind::Str(name)) => own(name),
        _ => return of,
    };
    of.with("name", name.as_str())
}

/// Whether a name matches one with `*`.
pub(super) fn glob(name: &str, pattern: &str) -> bool {
    let mut parts = pattern.split('*');
    let Some(mut rest) = parts.next().and_then(|first| name.strip_prefix(first)) else {
        return false;
    };
    let parts: Vec<&str> = parts.collect();
    let Some((last, middle)) = parts.split_last() else {
        return rest.is_empty();
    };
    for part in middle {
        match rest.find(part) {
            Some(at) => rest = rest.get(at + part.len()..).unwrap_or_default(),
            None => return false,
        }
    }
    rest.ends_with(last)
}

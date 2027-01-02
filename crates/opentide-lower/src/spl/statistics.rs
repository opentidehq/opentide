//! The commands that count: `stats`, `eventstats`, `streamstats`, `top`,
//! `tstats` and `bin`.

use vstd::prelude::*;

use super::aggregates::Aggregates;
use super::columns::Columns;
use super::mixed::charted;
use super::pins::put;
use super::plain::{Does, Search, Source, Stage, WordKind};
use super::read::flag;
use super::stages::says;
use super::table::{Column, Kind, Running, Table, number, own, whole};
use super::{Lowering, plan};
use crate::form::{
    Agg, Aggregate, Boxed, Choice, Constant, Frame, From as Who, Keys, Limit, Plan, Predicate,
    Term, Why, int,
};
use crate::words::{DropKeep, ListKey, Maps, MissingKey, OnEmpty, Repeats};

/// The names after `by`, each once, `None` where one is no name.
// unproved(pending #5244)
fn by(of: Option<&[String]>) -> Option<Vec<String>> {
    let mut names: Vec<String> = Vec::new();
    for name in of? {
        if name.is_empty() {
            return None;
        }
        if !names.contains(name) {
            names.push(name.clone());
        }
    }
    Some(names)
}

/// A value as a key. Splunk compares keys as texts; a time stays one.
// unproved(pending #5244)
fn key(of: &super::expression::Val) -> Term {
    if of.kind == Kind::Time {
        of.term.again()
    } else {
        super::counted::texts(of)
    }
}

/// What is known of a key's column after.
#[verus_spec(r =>
    ensures
        r.kind == (if of.kind is Num {
            Kind::Text
        } else {
            of.kind
        }),
        !r.list,
        r.evaluated == of.evaluated,
)]
fn key_column(of: Column) -> Column {
    let kind = match of.kind {
        Kind::Num => Kind::Text,
        kind => kind,
    };
    Column {
        kind,
        list: false,
        ..of
    }
}

/// The rows of a stats command by its keys, as texts.
// unproved(pending #5244): only `grouped` calls it: the old `stats` and `tstats`
fn sorted(keys: &[String]) -> Running {
    let read = |name: &String| (Term::field(&own(name), None), false);
    Running::By(keys.iter().map(read).collect())
}

/// The rows with what the aggregates are computed into.
// unproved(pending #5244): only `grouped` and `windowed` call it: the old `stats`, `tstats`,
// `eventstats` and `streamstats`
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
    /// The keys of a group: each value of a field that has several is one, and a
    /// row counts once more for each time a value is repeated. A row without one
    /// but `_time` has `fill`, where there is one.
    // unproved(pending #5244)
    fn keys(&self, names: &[String], fill: Option<&str>, table: &Table) -> Keys<(String, Term)> {
        let mut lists = false;
        let all: Vec<(String, Term)> = names
            .iter()
            .map(|name| {
                let of = self.field(name, table);
                lists |= of.list;
                let key = match fill {
                    Some(fill) if name != "_time" => {
                        Term::call("coalesce", vec![key(&of), Term::text(fill)])
                    }
                    _ => key(&of),
                };
                (own(name), key)
            })
            .collect();
        if all.is_empty() {
            return Keys::None;
        }
        Keys::By(
            all,
            Choice::of(MissingKey::Drop),
            lists.then(|| Choice::of(ListKey::Every)),
        )
    }

    /// The rows in groups by these names. `fill` is the key of a row without one; the
    /// aggregates read the row as it is.
    // unproved(pending #5244)
    fn grouped(
        &mut self,
        names: &[String],
        fill: Option<&str>,
        made: Aggregates,
        table: Table,
    ) -> Table {
        let mut columns = Columns::new();
        for name in names {
            let of = table.column(name);
            columns.insert(name, key_column(of));
        }
        for (name, column) in &made.columns {
            columns.insert(name, *column);
        }
        // With nothing to read, a count still has a row, and another function
        // has not: without `by` and a count, there is a row only where an
        // aggregate has a value.
        let counts = made.all.iter().any(|a| {
            matches!(
                crate::form::under(a.draft(), "agg").map(|j| &j.kind),
                Some(opentide_mir::Kind::Str(agg)) if agg == "count" || agg == "distinct"
            )
        });
        let empty = if counts { OnEmpty::Row } else { OnEmpty::None };
        let valued = (names.is_empty() && !counts).then(|| {
            let some =
                (made.columns.iter()).map(|(n, _)| Predicate::present(Term::field(&own(n), None)));
            Predicate::some_of(some.collect())
        });
        let keys = self.keys(names, fill, &table);
        let mut made = made;
        let aggs = std::mem::take(&mut made.all);
        let aggs = aggs.into_iter().map(named).collect();
        let mut plan = finished(table.plan.group(keys, aggs, empty), made);
        if let Some(valued) = valued {
            plan = plan.filter(valued);
        }
        let order = sorted(names);
        Table::of(plan, columns, order)
    }

    // unproved(pending #5244): what `counted` leaves: `first`, `last` and `list` read a running order whose ties each node picks for itself, `range` and the percentiles need a `map` after the group, and a `chart` stands in an order of its own
    pub(super) fn stats(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let name = of.name.as_str();
        let Does::Counts(counts) = &of.does else {
            return Err(table);
        };
        let (Some(mut names), false) = (by(counts.by.as_deref()), counts.has_where) else {
            return Err(table);
        };
        if name == "chart" {
            // One field makes the rows; a second one makes columns. Without one there is one row.
            match counts.over.as_slice() {
                [] => {}
                [Some(one)] => names.insert(0, one.clone()),
                _ => return Err(table),
            }
            if names.len() > 1 {
                return Err(table);
            }
        }
        if of.options.iter().any(|option| {
            matches!(option.name.as_str(), "allnum" | "dedup_splitvals")
                && flag(&option.value) != Some(false)
        }) {
            return Err(table);
        }
        let Some(made) = self.aggregates(&counts.items, &table, false) else {
            return Err(table);
        };
        let mut after = self.grouped(&names, None, made, table);
        if name == "chart" {
            after = match names.as_slice() {
                [one] => charted(one, after),
                _ => Table {
                    order: Running::Unknown,
                    ..after
                },
            };
        }
        Ok(after)
    }

    // unproved(pending #5244): what `beside` leaves: options, and the aggregates that `counted` leaves
    pub(super) fn eventstats(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let Does::Counts(counts) = &of.does else {
            return Err(table);
        };
        let Some(names) = by(counts.by.as_deref()) else {
            return Err(table);
        };
        if of.options.iter().any(|o| flag(&o.value) != Some(false)) {
            return Err(table);
        }
        let Some(made) = self.aggregates(&counts.items, &table, false) else {
            return Err(table);
        };
        Ok(self.windowed(&names, Frame::All, made, table, of.at.span))
    }

    /// Aggregates beside each row. A row without a key has none.
    // unproved(pending #5244): only what `beside` leaves out comes here: a `streamstats` with `allnum=t`, a reset, or a `window` with `by`, `earliest` or `latest`, `first`, `last` and `list`, and what `stats` has no proof of
    fn windowed(
        &mut self,
        names: &[String],
        frame: Frame,
        made: Aggregates,
        table: Table,
        at: opentide_core::ByteSpan,
    ) -> Table {
        let keys: Vec<Term> = names
            .iter()
            .map(|name| key(&self.field(name, &table)))
            .collect();
        let mut made = made;
        let written: Vec<String> = made.columns.iter().map(|(n, _)| n.clone()).collect();
        let mut table = super::pins::pinned(table, &written);
        let order = match frame {
            Frame::All => super::search::any_order(),
            Frame::Rows(..) => table.running(self.session.profile),
        };
        for name in &written {
            let was = table.column(name);
            // A row without a key, and an aggregate of nothing, leave the field as it was.
            if !table.may_have(name) || names.is_empty() && made.always(name) {
                continue;
            }
            // A time keeps its old time. Beside anything else that an event may have in
            // that field it stays a time too, but nothing could be counted of the two.
            let times = || made.columns.iter().filter(|(n, _)| n == name);
            let some_time = times().any(|(_, column)| column.kind == Kind::Time);
            if was.kind == Kind::Time && times().all(|(_, column)| column.kind == Kind::Time) {
                let old = table.read(name);
                made.keep_old(name, old, was);
            } else if was.kind == Kind::Time || some_time && !table.columns.contains_key(name) {
                self.guess(at);
            } else {
                made.keep_old(name, Term::field(&own(name), None), was);
            }
        }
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

    // unproved(pending #5244): only a `streamstats` that `counted`, `charted` and `beside` give
    // back comes here, as `beside::told_besides` leaves out
    pub(super) fn streamstats(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let Does::Counts(counts) = &of.does else {
            return Err(table);
        };
        let Some(names) = by(counts.by.as_deref()) else {
            return Err(table);
        };
        let mut current = true;
        let mut global = true;
        let mut rows = 0_i64;
        for option in &of.options {
            match (option.name.as_str(), flag(&option.value)) {
                ("current", Some(says)) => current = says,
                ("global", Some(says)) => global = says,
                ("allnum", Some(false)) => {}
                ("window", _) => match option.value.parse::<i64>() {
                    // Splunk: "maximum size = 10000".
                    Ok(n @ 0..=10_000) => rows = n,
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
        let Some(made) = self.aggregates(&counts.items, &table, rows > 0) else {
            return Err(table);
        };
        if !current && made.reads_back(&table) {
            return Err(table);
        }
        let last = if current { 0 } else { -1 };
        let from = (rows > 0).then(|| last - rows + 1);
        Ok(self.windowed(
            &names,
            Frame::Rows(from, Some(last)),
            made,
            table,
            of.at.span,
        ))
    }

    /// `top` and `rare`: the values that are there most, or least.
    #[expect(
        clippy::too_many_lines,
        reason = "the options, the counts and their columns"
    )]
    // unproved(pending #5244): what `ranked` leaves: the share beside a `by` of `_time` or
    // `_indextime` that may hold a list, and a field of times
    pub(super) fn top(&mut self, top: bool, of: &Stage, table: Table) -> Result<Table, Table> {
        let mut limit = Some(Limit::by(Who::Default, 10));
        let mut count = "count".to_owned();
        let mut percent = "percent".to_owned();
        let mut show = (true, true);
        for option in &of.options {
            match (option.name.as_str(), flag(&option.value)) {
                ("limit", _) => match option.value.parse::<u32>() {
                    Ok(0) => limit = None,
                    Ok(n) => limit = Some(Limit::stated(n)),
                    Err(_) => return Err(table),
                },
                ("countfield", _) => count.clone_from(&option.value),
                ("percentfield", _) => percent.clone_from(&option.value),
                ("showcount", Some(says)) => show.0 = says,
                ("showperc", Some(says)) => show.1 = says,
                ("useother", Some(false)) => {}
                _ => return Err(table),
            }
        }
        let Does::Top(words) = &of.does else {
            return Err(table);
        };
        let mut names = Vec::new();
        let mut split = None;
        for part in words {
            match part.kind {
                WordKind::Number if names.is_empty() => match part.text.parse::<u32>() {
                    Ok(n @ 1..) => limit = Some(Limit::stated(n)),
                    _ => return Err(table),
                },
                WordKind::Name if says(part, "by") && split.is_none() => {
                    split = Some(names.len());
                }
                WordKind::Name | WordKind::Quoted => names.push(part.name.clone()),
                _ => return Err(table),
            }
        }
        let split = split.unwrap_or(names.len());
        // A field that is named twice gives a column twice.
        let twice = (names.iter().enumerate()).any(|(i, name)| names[..i].contains(name));
        let unnamed = [&count, &percent]
            .into_iter()
            .chain(&names)
            .any(String::is_empty);
        if split == 0 || unnamed || twice || names.contains(&count) || names.contains(&percent) {
            return Err(table);
        }
        let per: Vec<String> = names.split_off(split);
        let mut columns = Columns::new();
        for name in names.iter().chain(&per) {
            let of = table.column(name);
            columns.insert(name, key_column(of));
        }
        let keys: Vec<String> = per.iter().chain(&names).cloned().collect();
        // A row counts once for each value of each field after `by`, repeated
        // ones too: such a list is opened into rows before anything is counted.
        let mut table = table;
        for name in &per {
            if self.field(name, &table).list {
                let one = Column {
                    list: false,
                    ..table.column(name)
                };
                table = table.with(|plan| {
                    let column = vec![(own(name), own(name))];
                    plan.expand(column, DropKeep::Drop, DropKeep::Drop, Maps::One)
                });
                table.set(name, one);
            }
        }
        let read = |name: &String| Term::field(&own(name), None);
        let hits = || Term::field("$count", None);
        // What a percentage is of are the rows that have every field, however many
        // values they have.
        let there = names
            .iter()
            .map(|n| Predicate::present(self.field(n, &table).plain()));
        let there = there.collect();
        let whole_of = per.iter().map(|n| key(&self.field(n, &table))).collect();
        let keys = self.keys(&keys, None, &table);
        let plan = table.plan.window(
            Keys::by(whole_of, MissingKey::Alone),
            super::search::any_order(),
            Frame::All,
            vec![Aggregate::new("$all", Agg::Rows).only(Predicate::all(there))],
        );
        let plan = plan.group(
            keys,
            vec![
                Aggregate::new("$count", Agg::Rows),
                Aggregate::new("$all", Agg::Max(Term::field("$all", None))),
            ],
            OnEmpty::None,
        );
        // Among those as frequent the greatest value is first in `top`, the least in `rare`.
        let mut order = vec![(hits(), top)];
        order.extend(names.iter().map(|n| (read(n), top)));
        let running = super::table::ordered(order);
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
            columns.insert(&count, Column::one(Kind::Num));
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
            set.push((own(&percent), part));
            columns.insert(&percent, Column::one(Kind::Num));
        }
        let drop = crate::form::list(vec![crate::form::text("$count"), crate::form::text("$all")]);
        let plan = plan.map(set).with("drop", drop);
        Ok(Table::of(plan, columns, Running::Unknown))
    }

    /// `tstats`: a `stats` over a data model, or over what the index holds of
    /// each event.
    // unproved(pending #5244): what is proved goes through `tallied`: this has the rest, such as an
    // aggregate of `_time` beside a `span`
    pub(super) fn tstats(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let Does::Tstats(tstats) = &of.does else {
            return Err(table);
        };
        let Some(names) = by(tstats.by.as_deref()) else {
            return Err(table);
        };
        // A macro among the options may be any of them.
        if tstats.has_macro {
            return Err(table);
        }
        let mut summaries = false;
        let mut fill = None;
        let mut span = None;
        for option in &of.options {
            match (option.name.as_str(), flag(&option.value)) {
                ("summariesonly", Some(says)) => summaries = says,
                // "It must be a non-empty string."
                ("fillnull_value", _) if !option.value.is_empty() => {
                    fill = Some(option.value.as_str());
                }
                ("span", _) => span = Some(option.value.as_str()),
                ("prestats" | "append", Some(false))
                | ("allow_old_summaries" | "local" | "include_reduced_buckets", Some(_))
                | ("chunk_size", _) => {}
                _ => return Err(table),
            }
        }
        let source = match &tstats.source {
            Source::Events => "events".to_owned(),
            Source::Model(model) => model.clone(),
            // `from sid=` and namespaces.
            Source::Other => return Err(table),
        };
        let mut events = Table::events(plan(&[source]));
        let terms = tstats.terms.as_ref();
        let test = terms.and_then(|t| t.terms.as_ref());
        let test = test.map(|t| self.search_test(t, &events));
        let none = Search {
            terms: None,
            times: Vec::new(),
        };
        events = self.window(events, terms.unwrap_or(&none), true);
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
        // An aggregate of `_time` reads the time itself, not the span it is in.
        let Some(made) = self.aggregates(&tstats.items, &events, false) else {
            return Err(table);
        };
        if names.iter().any(|n| n == "_time") {
            let Some(cut) = span.and_then(|s| self.cut(Term::field("$time", None), s)) else {
                // Without a span Splunk takes one from the window's length.
                return Err(table);
            };
            events = put(events, "_time", cut, Column::one(Kind::Time));
        } else if span.is_some() {
            return Err(table);
        }
        Ok(self.grouped(&names, fill, made, events))
    }

    /// `bin` of a number, and of a time that is not `_time`: [`binned`](super::binned) has the
    /// rest.
    // unproved(pending #5244): `bucket`, `discretize` and `bin` that `binned::binned` gives back
    // come here: any options but one `span`, a field but `_time`, or a `_time` that is no time;
    // and those whose words were not read
    pub(super) fn bin(&mut self, of: &Stage, table: Table) -> Result<Table, Table> {
        let [option] = of.options.as_slice() else {
            return Err(table);
        };
        let Does::Bin(words) = &of.does else {
            return Err(table);
        };
        let (field, into) = match words.as_slice() {
            [field] => (field, field),
            [field, word, into] if says(word, "as") => (field, into),
            _ => return Err(table),
        };
        if option.name != "span" {
            return Err(table);
        }
        let (field, into) = (field.name.clone(), into.name.clone());
        let span = option.value.as_str();
        let read = self.field(&field, &table);
        if read.kind == Kind::Time {
            let Some(cut) = self.cut(read.term, span) else {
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
// unproved(pending #5244): only `grouped` and `windowed` call it: the old `stats`, `tstats`,
// `eventstats` and `streamstats`
fn named(of: Aggregate) -> Aggregate {
    let name = match crate::form::under(of.draft(), "name").map(|j| &j.kind) {
        Some(opentide_mir::Kind::Str(name)) if name.starts_with("$a") => return of,
        Some(opentide_mir::Kind::Str(name)) => own(name),
        _ => return of,
    };
    of.with("name", name.as_str())
}
